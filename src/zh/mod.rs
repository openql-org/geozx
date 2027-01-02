// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Placed ZH diagrams with parameterized H-boxes over any commutative ring.
//!
//! A Z spider is 1 if all of its legs agree and 0 otherwise. An H-box with parameter a
//! is a if all of its legs are 1, and 1 otherwise. Every rewrite here is exact, including
//! the global scalar, and needs no division. See `docs/specifications/zh.md`.
use crate::{
    Error, EuclideanSpace, EvaluationLimits, Result, SiteId,
    algebra::ring::Ring,
    tensor_network::{Leg, Tensor, TensorNetwork, volume},
};
use std::collections::{BTreeMap, BTreeSet};

mod convert;
mod rules;
pub use convert::ZhLabels;
pub use rules::{ZhOptions, ZhReport};

/// Identifier of a node; never reused within one diagram.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ZhNodeId(usize);
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ZhKind<T> {
    Boundary,
    Z,
    /// An H-box with its parameter.
    H(T),
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ZhNode<T> {
    pub kind: ZhKind<T>,
    pub site: SiteId,
    legs: Vec<ZhNodeId>,
}
impl<T> ZhNode<T> {
    /// Neighbors with multiplicity; a self-loop occurs twice.
    pub fn legs(&self) -> &[ZhNodeId] {
        &self.legs
    }
}
type Support = BTreeSet<ZhNodeId>;

/// An undirected diagram with ordered inputs and outputs. Wires between different sites
/// are transports, whose cost `to_network` reports.
#[derive(Debug, Clone)]
pub struct ZhDiagram<R: Ring> {
    ring: R,
    space: EuclideanSpace,
    nodes: BTreeMap<ZhNodeId, ZhNode<R::Element>>,
    inputs: Vec<ZhNodeId>,
    outputs: Vec<ZhNodeId>,
    scalar: R::Element,
    next: usize,
}
impl<R: Ring> ZhDiagram<R> {
    pub fn new(ring: R, space: EuclideanSpace) -> Result<Self> {
        let scalar = ring.integer(1)?;
        Ok(Self {
            ring,
            space,
            nodes: BTreeMap::new(),
            inputs: vec![],
            outputs: vec![],
            scalar,
            next: 0,
        })
    }
    pub fn space(&self) -> &EuclideanSpace {
        &self.space
    }
    pub fn scalar(&self) -> &R::Element {
        &self.scalar
    }
    pub fn nodes(&self) -> impl Iterator<Item = (ZhNodeId, &ZhNode<R::Element>)> {
        self.nodes.iter().map(|(&id, node)| (id, node))
    }
    pub fn node(&self, id: ZhNodeId) -> Result<&ZhNode<R::Element>> {
        self.nodes.get(&id).ok_or(Error::UnknownNode)
    }
    pub fn inputs(&self) -> &[ZhNodeId] {
        &self.inputs
    }
    pub fn outputs(&self) -> &[ZhNodeId] {
        &self.outputs
    }
    pub fn multiply_scalar(&mut self, value: &R::Element) -> Result<()> {
        self.scalar = self.ring.mul(&self.scalar, value)?;
        Ok(())
    }
    pub fn add_node(&mut self, kind: ZhKind<R::Element>, site: SiteId) -> Result<ZhNodeId> {
        self.space.site(site)?;
        let id = ZhNodeId(self.next);
        self.next += 1;
        let legs = vec![];
        self.nodes.insert(id, ZhNode { kind, site, legs });
        Ok(id)
    }
    /// Join two nodes by a wire. Parallel wires and self-loops are allowed.
    pub fn connect(&mut self, a: ZhNodeId, b: ZhNodeId) -> Result<()> {
        self.node(a)?;
        self.node(b)?;
        for (from, to) in [(a, b), (b, a)] {
            self.nodes.entry(from).and_modify(|n| n.legs.push(to));
        }
        Ok(())
    }
    /// Every boundary node must occur exactly once across both lists.
    pub fn set_boundaries(&mut self, inputs: Vec<ZhNodeId>, outputs: Vec<ZhNodeId>) -> Result<()> {
        let listed: Support = inputs.iter().chain(&outputs).copied().collect();
        let actual: Support = self
            .nodes()
            .filter_map(|(id, n)| (n.kind == ZhKind::Boundary).then_some(id))
            .collect();
        if listed != actual || listed.len() != inputs.len() + outputs.len() {
            return Err(Error::InvalidBoundary);
        }
        (self.inputs, self.outputs) = (inputs, outputs);
        Ok(())
    }
    /// Check the boundary lists and that every boundary has one leg.
    pub fn validate(&self) -> Result<()> {
        for (id, node) in self.nodes() {
            if node.kind == ZhKind::Boundary {
                if !self.inputs.contains(&id) && !self.outputs.contains(&id) {
                    return Err(Error::InvalidBoundary);
                }
                if node.legs.len() != 1 {
                    return Err(Error::InvalidArity {
                        expected: 1,
                        actual: node.legs.len(),
                    });
                }
            }
        }
        Ok(())
    }
    /// Apply a ring homomorphism to every parameter and the scalar.
    pub fn base_change<S: Ring>(
        &self,
        ring: S,
        mut map: impl FnMut(&R::Element) -> Result<S::Element>,
    ) -> Result<ZhDiagram<S>> {
        let mut nodes = BTreeMap::new();
        for (&id, node) in &self.nodes {
            let kind = match &node.kind {
                ZhKind::Boundary => ZhKind::Boundary,
                ZhKind::Z => ZhKind::Z,
                ZhKind::H(a) => ZhKind::H(map(a)?),
            };
            let (site, legs) = (node.site, node.legs.clone());
            nodes.insert(id, ZhNode { kind, site, legs });
        }
        Ok(ZhDiagram {
            ring,
            space: self.space.clone(),
            nodes,
            inputs: self.inputs.clone(),
            outputs: self.outputs.clone(),
            scalar: map(&self.scalar)?,
            next: self.next,
        })
    }
    /// Write the diagram as a placed tensor network with outputs, then inputs, as open
    /// legs. Dense tensors are bounded by `max_entries`.
    pub fn to_network(&self, limits: EvaluationLimits) -> Result<TensorNetwork<R>>
    where
        R: Clone,
    {
        self.validate()?;
        let mut network = TensorNetwork::new(self.ring.clone(), self.space.clone());
        let [zero, one] = [self.ring.integer(0)?, self.ring.integer(1)?];
        let mut tensors = BTreeMap::new();
        for (id, node) in self.nodes() {
            // A boundary is an identity with one open axis.
            let axes = match node.kind {
                ZhKind::Boundary => 2,
                _ => node.legs.len(),
            };
            let size = volume(std::iter::repeat_n(2, axes))?;
            if size > limits.max_entries {
                return Err(Error::EvaluationLimit(Some("max_entries")));
            }
            let mut data = match &node.kind {
                ZhKind::H(_) => vec![one.clone(); size],
                _ => vec![zero.clone(); size],
            };
            match &node.kind {
                ZhKind::H(a) => data[size - 1] = a.clone(),
                _ => {
                    data[0] = one.clone();
                    data[size - 1] = self.ring.add(&data[size - 1], &one)?;
                }
            }
            let tensor = Tensor::new(vec![2; axes], data)?;
            tensors.insert(id, (network.add_tensor(node.site, tensor)?, 0));
        }
        let mut next = |id| {
            let (tensor, used) = tensors[&id];
            tensors.insert(id, (tensor, used + 1));
            Leg { tensor, axis: used }
        };
        for (id, node) in self.nodes() {
            let loops = node.legs.iter().filter(|&&other| other == id).count() / 2;
            let others = node.legs.iter().filter(|&&other| other > id);
            for &other in others.chain(std::iter::repeat_n(&id, loops)) {
                let (a, b) = (next(id), next(other));
                network.bond(a, b)?;
            }
        }
        for &id in self.outputs.iter().chain(&self.inputs) {
            network.open(next(id))?;
        }
        if self.scalar != one {
            let site = self.nodes.values().next().map(|n| n.site);
            let site = site.or_else(|| self.space.sites().next().map(|(id, _)| id));
            let scalar = Tensor::new(vec![], vec![self.scalar.clone()])?;
            network.add_tensor(site.ok_or(Error::UnknownSite)?, scalar)?;
        }
        Ok(network)
    }

    /// Evaluate exactly, with one binary axis for each output, then each input. Z spiders
    /// are summed one at a time as shared variables, always the one with the smallest next
    /// table. `max_entries` bounds every table, and `max_work` the products and searches.
    pub fn evaluate(&self, limits: EvaluationLimits) -> Result<Tensor<R::Element>>
    where
        R: Clone,
    {
        let mut source = self.clone();
        source.normalize()?;
        let ring = &self.ring;
        let mut work = limits.max_work;
        let mut tables = vec![];
        let mut summed = Support::new();
        for (id, node) in source.nodes() {
            match &node.kind {
                ZhKind::Boundary => {}
                ZhKind::Z => {
                    let open = |x: &ZhNodeId| source.nodes[x].kind == ZhKind::Boundary;
                    if !node.legs.iter().any(open) {
                        summed.insert(id);
                    }
                }
                ZhKind::H(a) => {
                    let mut data = vec![ring.integer(1)?; table_size(node.legs.len(), &limits)?];
                    let last = data.len() - 1;
                    data[last] = a.clone();
                    let variables = node.legs.clone();
                    tables.push(Table { variables, data });
                }
            }
        }
        loop {
            let mut best: Option<(usize, ZhNodeId)> = None;
            for &z in &summed {
                let near = tables.iter().filter(|t| t.variables.contains(&z));
                let union: Support = near.flat_map(|t| t.variables.iter().copied()).collect();
                work = work
                    .checked_sub(tables.len())
                    .ok_or(Error::EvaluationLimit(Some("max_work")))?;
                let candidate = (union.len(), z);
                best = Some(best.map_or(candidate, |old| old.min(candidate)));
            }
            let Some((_, z)) = best else { break };
            summed.remove(&z);
            let (near, far): (Vec<_>, Vec<_>) =
                tables.into_iter().partition(|t| t.variables.contains(&z));
            tables = far;
            let mut variables: Support = near.iter().flat_map(|t| &t.variables).copied().collect();
            variables.remove(&z);
            // The summed variable varies fastest.
            let order: Vec<_> = variables.iter().copied().chain([z]).collect();
            let size = table_size(variables.len(), &limits)?;
            let mut data = Vec::with_capacity(size);
            for k in 0..size {
                let zero = product(ring, &near, &order, 2 * k, &mut work)?;
                let one = product(ring, &near, &order, 2 * k + 1, &mut work)?;
                data.push(ring.add(&zero, &one)?);
            }
            let variables = variables.into_iter().collect();
            tables.push(Table { variables, data });
        }
        // Open legs on one spider must agree.
        let mut order = vec![];
        let mut open = vec![];
        for id in source.outputs.iter().chain(&source.inputs) {
            let z = source.node(*id)?.legs[0];
            let known = order.iter().position(|&x| x == z);
            open.push(known.unwrap_or(order.len()));
            if known.is_none() {
                order.push(z);
            }
        }
        let mut data = vec![ring.integer(0)?; table_size(open.len(), &limits)?];
        for k in 0..1usize << order.len() {
            let bit = |v: usize| k >> (order.len() - 1 - v) & 1;
            let index = open.iter().fold(0, |index, &v| 2 * index + bit(v));
            let value = product(ring, &tables, &order, k, &mut work)?;
            data[index] = ring.mul(&value, &source.scalar)?;
        }
        Tensor::new(vec![2; open.len()], data)
    }

    fn is_z(&self, id: ZhNodeId) -> bool {
        self.nodes.get(&id).is_some_and(|n| n.kind == ZhKind::Z)
    }
    fn parameter(&self, id: ZhNodeId) -> Result<&R::Element> {
        match &self.node(id)?.kind {
            ZhKind::H(a) => Ok(a),
            _ => Err(Error::InvalidGraphRewrite),
        }
    }
    /// Remove one wire between two nodes.
    fn cut(&mut self, a: ZhNodeId, b: ZhNodeId) {
        for (from, to) in [(a, b), (b, a)] {
            self.nodes.entry(from).and_modify(|n| {
                let found = n.legs.iter().position(|&x| x == to);
                found.map(|k| n.legs.swap_remove(k));
            });
        }
    }
    /// Remove a node and its wires, returning its former legs.
    fn detach(&mut self, id: ZhNodeId) -> Vec<ZhNodeId> {
        let legs = self.nodes.remove(&id).map_or(vec![], |n| n.legs);
        for &other in &legs {
            self.nodes
                .entry(other)
                .and_modify(|n| n.legs.retain(|&x| x != id));
        }
        legs
    }
    /// Remove a node and give its wires, including self-loops, to another node.
    fn redirect(&mut self, from: ZhNodeId, to: ZhNodeId) -> Result<()> {
        let legs = self.detach(from);
        let loops = legs.iter().filter(|&&x| x == from).count() / 2;
        let others = legs.iter().filter(|&&x| x != from);
        for &other in others.chain(std::iter::repeat_n(&to, loops)) {
            self.connect(to, other)?;
        }
        Ok(())
    }
}
/// Values for all assignments of its variables; the first varies slowest.
struct Table<T> {
    variables: Vec<ZhNodeId>,
    data: Vec<T>,
}
fn table_size(variables: usize, limits: &EvaluationLimits) -> Result<usize> {
    let size = volume(std::iter::repeat_n(2, variables))?;
    if size > limits.max_entries {
        return Err(Error::EvaluationLimit(Some("max_entries")));
    }
    Ok(size)
}
/// Product of the entries selected by an assignment, whose bits follow `order` with the
/// first variable in the highest place.
fn product<R: Ring>(
    ring: &R,
    tables: &[Table<R::Element>],
    order: &[ZhNodeId],
    assignment: usize,
    work: &mut usize,
) -> Result<R::Element> {
    let left = work.checked_sub(1 + tables.len());
    *work = left.ok_or(Error::EvaluationLimit(Some("max_work")))?;
    let mut result = ring.integer(1)?;
    for table in tables {
        let mut index = 0;
        for (k, variable) in order.iter().enumerate() {
            if let Some(at) = table.variables.iter().position(|v| v == variable) {
                let bit = assignment >> (order.len() - 1 - k) & 1;
                index |= bit << (table.variables.len() - 1 - at);
            }
        }
        result = ring.mul(&result, &table.data[index])?;
    }
    Ok(result)
}
