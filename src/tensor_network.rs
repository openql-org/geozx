// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Tensor networks with arbitrary finite dimensions whose tensors have sites.
//!
//! Coefficients come from any exact integral domain, so one placed network can be
//! evaluated in characteristic zero and after reduction at a prime. Positions affect
//! realization cost only, never the contracted tensor.
use crate::error::within;
use crate::{
    Cyclotomic8 as C, EdgeKind, Error, EuclideanSpace, EvaluationLimits, Graph, NodeKind, Result,
    SiteId, WireCost,
    algebra::ring::{CyclotomicRing, Ring},
    geometry::{EuclideanMetric, TransportMetric},
    spectrum::{CutState, PlacedState},
};
use std::collections::BTreeMap;

/// Product of dimensions; overflow is an error.
pub(crate) fn volume(dimensions: impl IntoIterator<Item = usize>) -> Result<usize> {
    let mut dimensions = dimensions.into_iter();
    let product = dimensions.try_fold(1usize, |v, d| v.checked_mul(d));
    product.ok_or(Error::EvaluationLimit(None))
}

/// Dense row-major components; the first axis varies slowest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Tensor<T> {
    dimensions: Vec<usize>,
    data: Vec<T>,
}
impl<T> Tensor<T> {
    pub fn new(dimensions: Vec<usize>, data: Vec<T>) -> Result<Self> {
        let empty = dimensions.contains(&0);
        if empty || volume(dimensions.iter().copied())? != data.len() {
            return Err(Error::ShapeMismatch);
        }
        Ok(Self { dimensions, data })
    }
    pub fn dimensions(&self) -> &[usize] {
        &self.dimensions
    }
    pub fn data(&self) -> &[T] {
        &self.data
    }
    /// Apply a map to every component, such as a ring homomorphism.
    pub fn map<U>(&self, map: impl FnMut(&T) -> Result<U>) -> Result<Tensor<U>> {
        Ok(Tensor {
            dimensions: self.dimensions.clone(),
            data: self.data.iter().map(map).collect::<Result<_>>()?,
        })
    }
}
impl<T: Clone + PartialEq> Tensor<T> {
    /// Rank, over the fraction field, of the flattening whose rows are the axes marked
    /// true. The ring must be an integral domain; elimination uses no division.
    pub fn flattening_rank<R: Ring<Element = T>>(
        &self,
        ring: &R,
        rows: &[bool],
        max_work: usize,
    ) -> Result<usize> {
        if rows.len() != self.dimensions.len() {
            return Err(Error::InvalidCut);
        }
        let select = |side: bool| -> Vec<usize> {
            let axes = 0..rows.len();
            axes.filter(|&axis| rows[axis] == side).collect()
        };
        let labels: Vec<_> = (0..rows.len()).collect();
        let order = [select(true), select(false)].concat();
        let width = volume(select(false).iter().map(|&axis| self.dimensions[axis]))?;
        let mut work = max_work;
        let one = Labelled::scalar(ring)?;
        let source = Labelled {
            labels,
            tensor: self.clone(),
        };
        let flat = multiply(ring, &source, &one, order, self.data.len(), &mut work)?;
        let zero = ring.integer(0)?;
        let minus = ring.integer(-1)?;
        let mut matrix: Vec<Vec<T>> = flat.tensor.data.chunks(width).map(<[T]>::to_vec).collect();
        let mut rank = 0;
        for column in 0..width {
            let Some(pivot) = (rank..matrix.len()).find(|&r| matrix[r][column] != zero) else {
                continue;
            };
            matrix.swap(rank, pivot);
            let source = matrix[rank].clone();
            for row in &mut matrix[rank + 1..] {
                if row[column] == zero {
                    continue;
                }
                work = work
                    .checked_sub(width)
                    .ok_or(Error::EvaluationLimit(Some("max_work")))?;
                let scale = ring.mul(&row[column], &minus)?;
                for (x, y) in row.iter_mut().zip(&source) {
                    *x = ring.add(&ring.mul(x, &source[column])?, &ring.mul(y, &scale)?)?;
                }
            }
            rank += 1;
        }
        Ok(rank)
    }
}

/// Position of a tensor in its network.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TensorId(usize);
/// One axis of one tensor.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Leg {
    pub tensor: TensorId,
    pub axis: usize,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlacedTensor<T> {
    pub site: SiteId,
    pub tensor: Tensor<T>,
}
/// Every leg is either bonded to one other leg or listed once among the open legs.
#[derive(Debug, Clone)]
pub struct TensorNetwork<R: Ring> {
    ring: R,
    space: EuclideanSpace,
    tensors: Vec<PlacedTensor<R::Element>>,
    bonds: Vec<[Leg; 2]>,
    open: Vec<Leg>,
}
impl<R: Ring> TensorNetwork<R> {
    pub fn new(ring: R, space: EuclideanSpace) -> Self {
        Self {
            ring,
            space,
            tensors: vec![],
            bonds: vec![],
            open: vec![],
        }
    }
    pub fn space(&self) -> &EuclideanSpace {
        &self.space
    }
    pub fn tensors(&self) -> impl Iterator<Item = (TensorId, &PlacedTensor<R::Element>)> {
        let tensors = self.tensors.iter().enumerate();
        tensors.map(|(i, tensor)| (TensorId(i), tensor))
    }
    pub fn bonds(&self) -> &[[Leg; 2]] {
        &self.bonds
    }
    pub fn open_legs(&self) -> &[Leg] {
        &self.open
    }
    pub fn add_tensor(&mut self, site: SiteId, tensor: Tensor<R::Element>) -> Result<TensorId> {
        self.space.site(site)?;
        self.tensors.push(PlacedTensor { site, tensor });
        Ok(TensorId(self.tensors.len() - 1))
    }
    fn placed(&self, id: TensorId) -> Result<&PlacedTensor<R::Element>> {
        self.tensors.get(id.0).ok_or(Error::InvalidTensorNetwork)
    }
    fn dimension(&self, leg: Leg) -> Result<usize> {
        let dimensions = &self.placed(leg.tensor)?.tensor.dimensions;
        let dimension = dimensions.get(leg.axis).copied();
        dimension.ok_or(Error::InvalidTensorNetwork)
    }
    fn is_free(&self, leg: Leg) -> bool {
        !self.bonds.iter().flatten().any(|&used| used == leg) && !self.open.contains(&leg)
    }
    /// Sum over the common index of two unused legs of equal dimension.
    pub fn bond(&mut self, a: Leg, b: Leg) -> Result<()> {
        if self.dimension(a)? != self.dimension(b)? {
            return Err(Error::ShapeMismatch);
        }
        if a == b || !self.is_free(a) || !self.is_free(b) {
            return Err(Error::InvalidTensorNetwork);
        }
        self.bonds.push([a, b]);
        Ok(())
    }
    /// Append an unused leg to the ordered axes of the contracted tensor.
    pub fn open(&mut self, leg: Leg) -> Result<()> {
        self.dimension(leg)?;
        if !self.is_free(leg) {
            return Err(Error::InvalidTensorNetwork);
        }
        self.open.push(leg);
        Ok(())
    }
    /// Move a tensor to another site; the contracted tensor is unchanged.
    pub fn relocate(&mut self, id: TensorId, site: SiteId) -> Result<()> {
        self.space.site(site)?;
        self.placed(id)?;
        self.tensors[id.0].site = site;
        Ok(())
    }
    /// Sum over bonds between different sites of distance times log2(dimension). For
    /// dimension two this is the qubit cost of `wire_cost`.
    pub fn wire_cost(&self, metric: &dyn TransportMetric) -> Result<WireCost> {
        let mut result = WireCost {
            value: 0.,
            transport_count: 0,
        };
        for &[a, b] in &self.bonds {
            let sites = [self.placed(a.tensor)?.site, self.placed(b.tensor)?.site];
            if sites[0] != sites[1] {
                let length = metric.distance(&self.space, sites[0], sites[1])?;
                result.value += length * (self.dimension(a)? as f64).log2();
                result.transport_count += 1;
            }
        }
        if !result.value.is_finite() {
            return Err(Error::GeometryOverflow);
        }
        Ok(result)
    }
    /// Apply a ring homomorphism to every component, keeping all positions and bonds.
    pub fn base_change<S: Ring>(
        &self,
        ring: S,
        mut map: impl FnMut(&R::Element) -> Result<S::Element>,
    ) -> Result<TensorNetwork<S>> {
        let mut tensors = vec![];
        for placed in &self.tensors {
            tensors.push(PlacedTensor {
                site: placed.site,
                tensor: placed.tensor.map(&mut map)?,
            });
        }
        Ok(TensorNetwork {
            ring,
            space: self.space.clone(),
            tensors,
            bonds: self.bonds.clone(),
            open: self.open.clone(),
        })
    }
    /// Contract exactly, choosing the smallest next intermediate tensor. The axes are
    /// the open legs in order. `max_edges` bounds bonds and `max_entries` each tensor.
    pub fn contract(&self, limits: EvaluationLimits) -> Result<Tensor<R::Element>> {
        if self.bonds.len() > limits.max_edges {
            return Err(Error::EvaluationLimit(Some("max_edges")));
        }
        let mut names = BTreeMap::new();
        for (name, legs) in self.bonds.iter().enumerate() {
            names.extend(legs.map(|leg| (leg, name)));
        }
        let outputs = self.bonds.len()..self.bonds.len() + self.open.len();
        names.extend(self.open.iter().copied().zip(outputs.clone()));
        let mut work = limits.max_work;
        let one = Labelled::scalar(&self.ring)?;
        let mut parts = vec![];
        for (tensor, placed) in self.tensors() {
            let axes = 0..placed.tensor.dimensions.len();
            let labels = axes.map(|axis| names.get(&Leg { tensor, axis }).copied());
            let labels: Option<Vec<_>> = labels.collect();
            let part = Labelled {
                labels: labels.ok_or(Error::InvalidTensorNetwork)?,
                tensor: placed.tensor.clone(),
            };
            // Bonds inside one tensor are traces.
            let once = |l: &&usize| part.labels.iter().filter(|x| x == l).count() == 1;
            let kept = part.labels.iter().filter(once).copied().collect();
            parts.push(multiply(
                &self.ring,
                &part,
                &one,
                kept,
                limits.max_entries,
                &mut work,
            )?);
        }
        while parts.len() > 1 {
            let mut best = None;
            for a in 0..parts.len() {
                for b in a + 1..parts.len() {
                    work = work
                        .checked_sub(1)
                        .ok_or(Error::EvaluationLimit(Some("max_work")))?;
                    let shared = parts[a].labels.iter().any(|l| parts[b].labels.contains(l));
                    let size = volume(parts[a].remaining(&parts[b]).into_iter().map(|(_, d)| d));
                    // Outer products only remain when nothing is connected.
                    let key = (!shared, size.unwrap_or(usize::MAX), a, b);
                    best = Some(best.map_or(key, |old| key.min(old)));
                }
            }
            let Some((_, _, a, b)) = best else { break };
            let second = parts.swap_remove(b);
            let kept = parts[a].remaining(&second).into_iter().map(|(l, _)| l);
            let kept = kept.collect();
            parts[a] = multiply(
                &self.ring,
                &parts[a],
                &second,
                kept,
                limits.max_entries,
                &mut work,
            )?;
        }
        let last = parts.pop().unwrap_or(one.clone());
        let order = outputs.collect();
        let result = multiply(
            &self.ring,
            &last,
            &one,
            order,
            limits.max_entries,
            &mut work,
        )?;
        Ok(result.tensor)
    }
}
#[derive(Clone)]
struct Labelled<T> {
    labels: Vec<usize>,
    tensor: Tensor<T>,
}
impl<T> Labelled<T> {
    fn scalar<R: Ring<Element = T>>(ring: &R) -> Result<Self> {
        Ok(Self {
            labels: vec![],
            tensor: Tensor {
                dimensions: vec![],
                data: vec![ring.integer(1)?],
            },
        })
    }
    fn axes(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        let dimensions = self.tensor.dimensions.iter().copied();
        self.labels.iter().copied().zip(dimensions)
    }
    /// Labels and dimensions left after summing those shared with another tensor.
    fn remaining(&self, other: &Self) -> Vec<(usize, usize)> {
        let mine = self.axes().filter(|(l, _)| !other.labels.contains(l));
        let theirs = other.axes().filter(|(l, _)| !self.labels.contains(l));
        mine.chain(theirs).collect()
    }
    /// Offset per unit of a label; a repeated label moves along its diagonal.
    fn stride(&self, label: usize) -> usize {
        let mut stride = 1;
        let mut total = 0;
        for (l, dimension) in self.axes().collect::<Vec<_>>().into_iter().rev() {
            if l == label {
                total += stride;
            }
            stride *= dimension;
        }
        total
    }
}
/// Multiply two tensors and sum over every label that is not kept.
fn multiply<R: Ring>(
    ring: &R,
    a: &Labelled<R::Element>,
    b: &Labelled<R::Element>,
    kept: Vec<usize>,
    max_entries: usize,
    work: &mut usize,
) -> Result<Labelled<R::Element>> {
    let all: BTreeMap<_, _> = a.axes().chain(b.axes()).collect();
    let summed: Vec<_> = all.keys().copied().filter(|l| !kept.contains(l)).collect();
    let dimensions: Vec<_> = kept.iter().map(|l| all[l]).collect();
    let entries = volume(dimensions.iter().copied())?;
    let inner = volume(summed.iter().map(|l| all[l]))?;
    let cost = entries
        .checked_mul(inner)
        .ok_or(Error::EvaluationLimit(None))?;
    if entries > max_entries {
        return Err(Error::EvaluationLimit(Some("max_entries")));
    }
    *work = work
        .checked_sub(cost)
        .ok_or(Error::EvaluationLimit(Some("max_work")))?;
    let steps = |labels: &[usize]| -> Vec<(usize, usize, usize)> {
        let step = |&l: &usize| (all[&l], a.stride(l), b.stride(l));
        labels.iter().map(step).collect()
    };
    let offsets = |steps: &[(usize, usize, usize)], mut index: usize| {
        let (mut x, mut y) = (0, 0);
        for &(dimension, along_a, along_b) in steps.iter().rev() {
            x += index % dimension * along_a;
            y += index % dimension * along_b;
            index /= dimension;
        }
        (x, y)
    };
    let (outer, sums) = (steps(&kept), steps(&summed));
    let sums: Vec<_> = (0..inner).map(|k| offsets(&sums, k)).collect();
    let mut data = Vec::with_capacity(entries);
    for k in 0..entries {
        let (x, y) = offsets(&outer, k);
        let mut total = ring.integer(0)?;
        for (dx, dy) in &sums {
            let term = ring.mul(&a.tensor.data[x + dx], &b.tensor.data[y + dy])?;
            total = ring.add(&total, &term)?;
        }
        data.push(total);
    }
    Ok(Labelled {
        labels: kept,
        tensor: Tensor { dimensions, data },
    })
}

impl TensorNetwork<CyclotomicRing> {
    /// Write a placed ZX diagram as a network with outputs, then inputs, as open legs.
    /// Contraction gives the row-major entries of its matrix, and the wire cost is
    /// unchanged. Dense spider tensors are bounded by `max_entries`.
    pub fn from_graph(graph: &Graph, limits: EvaluationLimits) -> Result<Self> {
        graph.validate()?;
        let mut network = Self::new(CyclotomicRing, graph.space().clone());
        let h = C::inv_sqrt_two();
        let minus = h.checked_mul(C::integer(-1))?;
        let hadamard = || Tensor::new(vec![2, 2], vec![h, h, h, minus]);
        let identity = || Tensor::new(vec![2, 2], vec![C::ONE, C::ZERO, C::ZERO, C::ONE]);
        let mut free = BTreeMap::new();
        let mut boundaries = BTreeMap::new();
        for (id, node) in graph.nodes() {
            let degree = graph.ports(id)?.len();
            let tensor = match node.kind {
                NodeKind::Boundary | NodeKind::Identity => identity()?,
                NodeKind::Hadamard => hadamard()?,
                NodeKind::ZSpider | NodeKind::XSpider => {
                    let size = volume(std::iter::repeat_n(2, degree))?;
                    if size > limits.max_entries {
                        return Err(Error::EvaluationLimit(Some("max_entries")));
                    }
                    let phase = node.phase.unwrap_or(crate::RationalPhase::ZERO);
                    let phase = C::from_phase(phase)?;
                    let mut data = vec![C::ZERO; size];
                    if node.kind == NodeKind::ZSpider {
                        data[0] = C::ONE;
                        data[size - 1] = data[size - 1].checked_add(phase)?;
                    } else {
                        // Sum over b of phase^b times the product of H[b, leg].
                        let norm = (0..degree).try_fold(C::ONE, |n, _| n.checked_mul(h))?;
                        for (k, entry) in data.iter_mut().enumerate() {
                            let sign = if k.count_ones() % 2 == 0 { 1 } else { -1 };
                            let one = phase.checked_mul(C::integer(sign))?;
                            *entry = norm.checked_mul(C::ONE.checked_add(one)?)?;
                        }
                    }
                    Tensor::new(vec![2; degree], data)?
                }
            };
            let tensor = network.add_tensor(node.site, tensor)?;
            free.insert(id, (tensor, 0));
            if node.kind == NodeKind::Boundary {
                boundaries.insert(id, Leg { tensor, axis: 1 });
            }
        }
        for (_, edge) in graph.edges() {
            let [mut a, b] = edge.endpoints.map(|id| {
                let next = free.entry(id).or_insert((TensorId(0), 0));
                next.1 += 1;
                Leg {
                    tensor: next.0,
                    axis: next.1 - 1,
                }
            });
            if edge.kind == EdgeKind::Hadamard {
                let site = graph.node(edge.endpoints[0])?.site;
                let tensor = network.add_tensor(site, hadamard()?)?;
                network.bond(a, Leg { tensor, axis: 0 })?;
                a = Leg { tensor, axis: 1 };
            }
            network.bond(a, b)?;
        }
        for id in graph.outputs().iter().chain(graph.inputs()) {
            network.open(boundaries[id])?;
        }
        let site = graph.nodes().next().map(|(_, n)| n.site);
        let site = site.or_else(|| graph.space().sites().next().map(|(id, _)| id));
        let scalar = graph.factor().apply_to_cyclotomic8(graph.scalar())?;
        match site {
            Some(site) => {
                network.add_tensor(site, Tensor::new(vec![], vec![scalar])?)?;
            }
            None if scalar == C::ONE => {}
            None => return Err(Error::UnknownSite),
        }
        Ok(network)
    }
}
impl PlacedState {
    /// Contract a network and place each open axis at the site of its tensor. All
    /// 2^(n-1) cut ranks are exact over the fraction field of the network's ring, so
    /// applying a base change first gives the functional at a prime. The zero tensor is
    /// rejected; `max_work` bounds the contraction and each elimination separately.
    pub fn from_network<R: Ring>(
        network: &TensorNetwork<R>,
        limits: EvaluationLimits,
    ) -> Result<Self> {
        let tensor = network.contract(limits)?;
        let mut sites = vec![];
        for leg in &network.open {
            sites.push(network.placed(leg.tensor)?.site);
        }
        Self::from_tensor(&network.ring, &tensor, network.space.clone(), sites, limits)
    }
    /// Place each axis of one tensor at its own site. This describes the tensor only; a
    /// realization by a network has a separate wire cost. Limits are as for a network.
    pub fn from_tensor<R: Ring>(
        ring: &R,
        tensor: &Tensor<R::Element>,
        space: EuclideanSpace,
        sites: Vec<SiteId>,
        limits: EvaluationLimits,
    ) -> Result<Self> {
        let factors = tensor.dimensions.len();
        let cuts = u32::try_from(factors.saturating_sub(1)).ok();
        let cuts = cuts.and_then(|n| 1usize.checked_shl(n));
        let limit = Error::EvaluationLimit;
        let cuts = within(cuts, limits.max_entries, "max_entries", limit)?;
        let mut ranks = vec![];
        for cut in 0..cuts {
            let side = (0..factors).map(|j| j > 0 && cut >> (j - 1) & 1 == 1);
            let side: Vec<_> = side.collect();
            // Ring elements need not be reduced, so zero is decided by the rank.
            match tensor.flattening_rank(ring, &side, limits.max_work)? {
                0 => return Err(Error::InvalidTensorNetwork),
                rank => ranks.push(rank),
            }
        }
        Self::new(CutState::tabulated(factors, ranks), space, sites)
    }
}
/// Move the chosen tensors among registered sites, one at a time, while the cost of
/// their bonds strictly decreases. Returns the final cost, a local minimum if fewer
/// than `max_sweeps` sweeps were needed. Contraction is unchanged.
pub fn improve_placement<R: Ring>(
    network: &mut TensorNetwork<R>,
    movable: &[TensorId],
    max_sweeps: usize,
) -> Result<WireCost> {
    let sites: Vec<_> = network.space.sites().map(|(id, _)| id).collect();
    let mut cost = network.wire_cost(&EuclideanMetric)?;
    for _ in 0..max_sweeps {
        let before = cost.value;
        for &id in movable {
            let mut best = network.placed(id)?.site;
            for &site in &sites {
                network.tensors[id.0].site = site;
                let candidate = network.wire_cost(&EuclideanMetric);
                match candidate {
                    Ok(candidate) if candidate.value < cost.value => {
                        (best, cost) = (site, candidate);
                    }
                    // Unrepresentable distances are never chosen.
                    _ => {}
                }
            }
            network.tensors[id.0].site = best;
        }
        if cost.value == before {
            break;
        }
    }
    Ok(cost)
}
