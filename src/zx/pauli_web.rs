// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Pauli webs: stabilizers and detecting regions of ZX diagrams, and propagation of
//! Pauli errors, with exact signs and without evaluating tensors.
//! See `docs/specifications/pauli-web.md`.
use crate::{
    EdgeId, EdgeKind, Error, Graph, NodeId, NodeKind, Port, Result, net::is_clifford, pauli::Pauli,
};
use std::collections::BTreeMap;

/// i^phase X^x Z^z on one wire.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Operator {
    x: bool,
    z: bool,
    phase: u8,
}
impl Operator {
    /// The Hermitian operator with these bits; Y = i X Z.
    fn hermitian((x, z): (bool, bool)) -> Self {
        let phase = u8::from(x & z);
        Self { x, z, phase }
    }
    fn axis((x, z): (bool, bool)) -> Pauli {
        match (x, z) {
            (false, false) => Pauli::I,
            (true, false) => Pauli::X,
            (true, true) => Pauli::Y,
            (false, true) => Pauli::Z,
        }
    }
    fn from_axis(axis: Pauli) -> Self {
        let x = matches!(axis, Pauli::X | Pauli::Y);
        Self::hermitian((x, matches!(axis, Pauli::Z | Pauli::Y)))
    }
    /// self after other.
    fn times(self, other: Self) -> Self {
        Self {
            x: self.x ^ other.x,
            z: self.z ^ other.z,
            phase: (self.phase + other.phase + 2 * u8::from(self.z & other.x)) % 4,
        }
    }
    /// Reversing the order of X and Z gives their commutation sign.
    fn transpose(self) -> Self {
        let phase = (self.phase + 2 * u8::from(self.x & self.z)) % 4;
        Self { phase, ..self }
    }
    fn hadamard(self) -> Self {
        let Self { x, z, phase } = self.transpose();
        Self { x: z, z: x, phase }
    }
}

/// A Pauli product on the ends of the edges that every spider fixes up to a sign.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PauliWeb {
    /// Axes at both ends of every edge on which the web is not trivial. They differ only on
    /// Hadamard edges, where X and Z are exchanged.
    pub edges: BTreeMap<EdgeId, [Pauli; 2]>,
    /// The relation that the web proves for the map D of the diagram.
    pub boundary: BoundaryPauli,
}
impl PauliWeb {
    /// Whether the web is trivial on every boundary.
    pub fn is_closed(&self) -> bool {
        let boundary = self.boundary.outputs.iter().chain(&self.boundary.inputs);
        boundary.clone().all(|&axis| axis == Pauli::I)
    }
    /// Whether an odd number of the errors anticommute with the web. A detecting region
    /// then changes its parity.
    pub fn detects(&self, errors: &[(Port, Pauli)]) -> bool {
        let odd = errors.iter().filter(|(port, axis)| {
            let ends = self.edges.get(&port.edge);
            let own = ends.and_then(|ends| ends.get(port.end)).copied();
            let own = own.unwrap_or(Pauli::I);
            own != Pauli::I && *axis != Pauli::I && own != *axis
        });
        odd.count() % 2 == 1
    }
}
/// The operator i^phase P_out D P_in, where D is the map of the diagram. Axes follow the
/// ordered outputs and inputs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryPauli {
    pub outputs: Vec<Pauli>,
    pub inputs: Vec<Pauli>,
    /// Power of i, from 0 to 3.
    pub phase: u8,
}
/// A row of a binary system; the last bit is the right-hand side.
type Row = Vec<u64>;
fn bit(row: &[u64], k: usize) -> bool {
    row[k / 64] >> (k % 64) & 1 == 1
}
fn flip(row: &mut [u64], k: usize) {
    row[k / 64] ^= 1 << (k % 64);
}
/// Reduce rows on the first columns and return the pivot column of each leading row.
fn eliminate(rows: &mut [Row], columns: usize, work: &mut usize) -> Result<Vec<usize>> {
    let mut pivots = vec![];
    for column in 0..columns {
        let rank = pivots.len();
        let Some(pivot) = (rank..rows.len()).find(|&r| bit(&rows[r], column)) else {
            continue;
        };
        rows.swap(rank, pivot);
        let source = rows[rank].clone();
        let cost = rows.len().saturating_mul(source.len());
        *work = work
            .checked_sub(cost)
            .ok_or(Error::PauliFlowLimit(Some("max_work")))?;
        for (r, row) in rows.iter_mut().enumerate() {
            if r != rank && bit(row, column) {
                for (word, other) in row.iter_mut().zip(&source) {
                    *word ^= other;
                }
            }
        }
        pivots.push(column);
    }
    Ok(pivots)
}

/// All Pauli webs of a diagram, as a binary vector space with a basis.
#[derive(Debug, Clone)]
pub struct PauliWebs<'a> {
    graph: &'a Graph,
    /// Edges in order of their identifiers. Edge k has the unknown bits 2k and 2k + 1 for
    /// x and z of the operator at its first end.
    edges: Vec<EdgeId>,
    /// Edge number and end of every leg of a node.
    legs: BTreeMap<NodeId, Vec<(usize, usize)>>,
    stabilizers: Vec<PauliWeb>,
    regions: Vec<PauliWeb>,
    max_work: usize,
}
impl<'a> PauliWebs<'a> {
    /// Find a basis. Spiders with a phase that is not a multiple of 1/2 allow only webs of
    /// their own color. `max_work` bounds the word operations of each elimination.
    pub fn new(graph: &'a Graph, max_work: usize) -> Result<Self> {
        graph.validate()?;
        let edges: Vec<_> = graph.edges().map(|(id, _)| id).collect();
        let mut legs: BTreeMap<_, Vec<_>> = graph.nodes().map(|(id, _)| (id, vec![])).collect();
        for (k, (_, edge)) in graph.edges().enumerate() {
            for (end, id) in edge.endpoints.iter().enumerate() {
                legs.entry(*id).or_default().push((k, end));
            }
        }
        let mut result = Self {
            graph,
            edges,
            legs,
            stabilizers: vec![],
            regions: vec![],
            max_work,
        };
        let none = vec![Operator::hermitian((false, false)); 2 * result.edges.len()];
        let columns = 2 * result.edges.len();
        let mut work = max_work;
        let mut rows = result.system(&none)?;
        let pivots = eliminate(&mut rows, columns, &mut work)?;
        // One solution for each free column, followed by its bits on the boundary.
        let ends: Vec<_> = graph.outputs().iter().chain(graph.inputs()).collect();
        let ends: Vec<_> = ends.iter().map(|id| result.legs[id][0]).collect();
        let mut kernel = vec![];
        for free in (0..columns).filter(|column| pivots.binary_search(column).is_err()) {
            let mut solution = vec![0; (columns + 2 * ends.len()).div_ceil(64)];
            flip(&mut solution, 2 * ends.len() + free);
            for (row, pivot) in rows.iter().zip(&pivots) {
                if bit(row, free) {
                    flip(&mut solution, 2 * ends.len() + pivot);
                }
            }
            for (k, &(edge, end)) in ends.iter().enumerate() {
                let own = |side| bit(&solution, 2 * ends.len() + 2 * edge + side);
                let (x, z) = result.across(edge, end, (own(0), own(1)));
                for (side, set) in [x, z].into_iter().enumerate() {
                    if set {
                        flip(&mut solution, 2 * k + side);
                    }
                }
            }
            kernel.push(solution);
        }
        // Webs without a pivot on the boundary are closed.
        let open = eliminate(&mut kernel, 2 * ends.len(), &mut work)?.len();
        for (k, solution) in kernel.iter().enumerate() {
            let own = |edge: usize| {
                let at = 2 * ends.len() + 2 * edge;
                (bit(solution, at), bit(solution, at + 1))
            };
            let axes: Vec<_> = (0..result.edges.len()).map(own).collect();
            let web = result.web(&axes, &none);
            if k < open {
                result.stabilizers.push(web);
            } else {
                result.regions.push(web);
            }
        }
        Ok(result)
    }
    /// A basis of the webs modulo closed webs: i^phase P_out D P_in = D for each of them. A
    /// nonzero Clifford diagram has one for every boundary.
    pub fn stabilizers(&self) -> &[PauliWeb] {
        &self.stabilizers
    }
    /// A basis of the closed webs. If one of them has phase 2, then D = -D = 0. For diagrams
    /// with only Clifford phases, D = 0 has no other cause except a spider without legs and
    /// with phase 1, which no web contains.
    pub fn detecting_regions(&self) -> &[PauliWeb] {
        &self.regions
    }
    /// Numbers of the detecting regions whose parity the errors change.
    pub fn syndrome(&self, errors: &[(Port, Pauli)]) -> Result<Vec<usize>> {
        self.insert(errors)?;
        let regions = self.regions.iter().enumerate();
        let changed = regions.filter(|(_, web)| web.detects(errors));
        Ok(changed.map(|(k, _)| k).collect())
    }
    /// Move errors to the boundary: the diagram with these errors is i^phase P_out D P_in.
    /// An error at a port acts on that end of the edge; errors at one port act in the order
    /// of the list. None means that no product of spider stabilizers removes them. For
    /// diagrams with only Clifford phases this happens exactly if the syndrome is not empty.
    pub fn propagate(&self, errors: &[(Port, Pauli)]) -> Result<Option<BoundaryPauli>> {
        let errors = self.insert(errors)?;
        let columns = 2 * self.edges.len();
        let mut work = self.max_work;
        let mut rows = self.system(&errors)?;
        let pivots = eliminate(&mut rows, columns, &mut work)?;
        if rows[pivots.len()..].iter().any(|row| bit(row, columns)) {
            return Ok(None);
        }
        let mut axes = vec![(false, false); self.edges.len()];
        for (row, pivot) in rows.iter().zip(pivots) {
            let axis = &mut axes[pivot / 2];
            let side = if pivot % 2 == 0 {
                &mut axis.0
            } else {
                &mut axis.1
            };
            *side = bit(row, columns);
        }
        Ok(Some(self.web(&axes, &errors).boundary))
    }
    /// Errors at both ends of every edge.
    fn insert(&self, errors: &[(Port, Pauli)]) -> Result<Vec<Operator>> {
        let mut result = vec![Operator::hermitian((false, false)); 2 * self.edges.len()];
        for (port, axis) in errors {
            let edge = self.edges.binary_search(&port.edge);
            let edge = edge.map_err(|_| Error::UnknownEdge)?;
            if port.end > 1 {
                return Err(Error::UnknownEdge);
            }
            let slot = &mut result[2 * edge + port.end];
            *slot = Operator::from_axis(*axis).times(*slot);
        }
        Ok(result)
    }
    /// Exchange x and z if this end is behind a Hadamard edge.
    fn across(&self, edge: usize, end: usize, (x, z): (bool, bool)) -> (bool, bool) {
        if end == 1 && self.is_hadamard(edge) {
            (z, x)
        } else {
            (x, z)
        }
    }
    fn is_hadamard(&self, edge: usize) -> bool {
        let edge = self.graph.edge(self.edges[edge]);
        edge.is_ok_and(|edge| edge.kind == EdgeKind::Hadamard)
    }
    /// Bits at one end, given those at the first end and the errors between them.
    fn end(
        &self,
        errors: &[Operator],
        edge: usize,
        end: usize,
        first: (bool, bool),
    ) -> (bool, bool) {
        if end == 0 {
            return first;
        }
        let [near, far] = [errors[2 * edge], errors[2 * edge + 1]];
        let (x, z) = self.across(edge, 1, (first.0 ^ near.x, first.1 ^ near.z));
        (x ^ far.x, z ^ far.z)
    }
    /// Linear conditions of all nodes on the bits at first ends.
    fn system(&self, errors: &[Operator]) -> Result<Vec<Row>> {
        let columns = 2 * self.edges.len();
        let mut rows = vec![];
        // Add the x or z bit at a leg to an equation.
        let add = |row: &mut Row, (edge, end): (usize, usize), z: bool| {
            let (constant_x, constant_z) = self.end(errors, edge, end, (false, false));
            let swapped = z ^ (end == 1 && self.is_hadamard(edge));
            flip(row, 2 * edge + usize::from(swapped));
            if if z { constant_z } else { constant_x } {
                flip(row, columns);
            }
        };
        let empty = || vec![0; columns / 64 + 1];
        for (id, node) in self.graph.nodes() {
            let legs = &self.legs[&id];
            match node.kind {
                NodeKind::Boundary => {}
                NodeKind::Identity | NodeKind::Hadamard => {
                    for z in [false, true] {
                        let mut row = empty();
                        add(&mut row, legs[0], z);
                        add(&mut row, legs[1], z ^ (node.kind == NodeKind::Hadamard));
                        rows.push(row);
                    }
                }
                NodeKind::ZSpider | NodeKind::XSpider => {
                    // In the terms of a Z spider: x agrees on all legs, and vanishes for
                    // other phases; the parity of z is x if the phase is 1/2 or 3/2.
                    let x = node.kind == NodeKind::XSpider;
                    let clifford = node.phase.is_none_or(is_clifford);
                    let mut parity = empty();
                    for &leg in legs {
                        add(&mut parity, leg, !x);
                    }
                    for (k, &leg) in legs.iter().enumerate() {
                        let mut row = empty();
                        add(&mut row, leg, x);
                        if clifford && k > 0 {
                            add(&mut row, legs[0], x);
                        }
                        if !clifford || k > 0 {
                            rows.push(row);
                        } else if node.phase.is_some_and(|p| p.denominator() == 2) {
                            add(&mut parity, leg, x);
                        }
                    }
                    rows.push(parity);
                }
            }
        }
        Ok(rows)
    }
    /// The web with these bits at first ends, and its phase. Every node tensor T satisfies
    /// P T = +-T for the product P of its legs. Inserting all of them and contracting the
    /// edges leaves the operators on the boundary.
    fn web(&self, axes: &[(bool, bool)], errors: &[Operator]) -> PauliWeb {
        let mut phase = 0;
        let mut edges = BTreeMap::new();
        let at = |(edge, end): (usize, usize)| self.end(errors, edge, end, axes[edge]);
        for (k, &id) in self.edges.iter().enumerate() {
            let ends = [at((k, 0)), at((k, 1))];
            if ends != [(false, false); 2] {
                edges.insert(id, ends.map(Operator::axis));
            }
            // The Bell pair moves the operator of one leg to the other as its transpose.
            let [near, far] =
                [0, 1].map(|end| errors[2 * k + end].times(Operator::hermitian(ends[end])));
            let far = if self.is_hadamard(k) {
                far.hadamard()
            } else {
                far
            };
            phase += far.transpose().times(near).phase;
        }
        for (id, node) in self.graph.nodes() {
            let legs = self.legs[&id].iter().map(|&leg| at(leg));
            let ys = legs.clone().filter(|&axis| axis == (true, true)).count();
            let ys = (ys % 4) as u8;
            phase += match node.kind {
                // Y Y^T = -1 for the identity between the two legs, one of them open for a
                // boundary, and Y H Y^T = H.
                NodeKind::Boundary => 2 * ys,
                NodeKind::Identity => ys,
                NodeKind::Hadamard => 0,
                NodeKind::ZSpider | NodeKind::XSpider => {
                    let x = node.kind == NodeKind::XSpider;
                    let mut turned = legs.map(|(a, b)| if x { b } else { a });
                    // Without X, the parity of Z is even. With it, y factors Y and the phase
                    // k/2 give i^(k - y), and exchanging the colors negates every Y.
                    if turned.next().unwrap_or(false) {
                        let k = node
                            .phase
                            .map_or(0, |p| p.numerator() * (2 / p.denominator()));
                        k as u8 + 4 - ys + if x { 2 * ys } else { 0 }
                    } else {
                        0
                    }
                }
            };
            phase %= 4;
        }
        let side = |ids: &[NodeId]| -> Vec<_> {
            let axes = ids.iter().map(|id| at(self.legs[id][0]));
            axes.map(Operator::axis).collect()
        };
        let boundary = BoundaryPauli {
            outputs: side(self.graph.outputs()),
            inputs: side(self.graph.inputs()),
            phase: 0,
        };
        // An operator on an input leg multiplies the map by its transpose.
        let ys = boundary.inputs.iter().filter(|&&axis| axis == Pauli::Y);
        let phase = ((usize::from(phase) + 2 * ys.count()) % 4) as u8;
        PauliWeb {
            edges,
            boundary: BoundaryPauli { phase, ..boundary },
        }
    }
}
