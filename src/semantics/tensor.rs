// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Exact evaluation of diagrams as dense matrices, within explicit limits.
use crate::error::within;
use crate::{Cyclotomic8 as C, EdgeKind, Error, Graph, NodeId, NodeKind, Result};
use std::collections::BTreeMap;

/// Explicit exponential reference evaluator limits, checked before allocation/enumeration.
#[derive(Debug, Clone, Copy)]
pub struct EvaluationLimits {
    pub max_edges: usize,
    pub max_entries: usize,
    /// Upper bound on assignment work, weighted by nodes and edges.
    pub max_work: usize,
}
impl Default for EvaluationLimits {
    fn default() -> Self {
        Self {
            max_edges: 128,
            max_entries: 4096,
            max_work: 2_000_000,
        }
    }
}

/// Row-major dense qubit map. Rows are output bits; columns are input bits.
/// First boundary in each ordered list is its most significant bit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Matrix {
    inputs: usize,
    outputs: usize,
    data: Vec<C>,
}
fn power_two(n: usize) -> Result<usize> {
    1usize
        .checked_shl(u32::try_from(n).ok().ok_or(Error::EvaluationLimit(None))?)
        .ok_or(Error::EvaluationLimit(None))
}
fn entries(inputs: usize, outputs: usize, limits: EvaluationLimits) -> Result<usize> {
    let n = inputs
        .checked_add(outputs)
        .ok_or(Error::EvaluationLimit(None))?;
    let count = power_two(n)?;
    if count > limits.max_entries {
        return Err(Error::EvaluationLimit(Some("max_entries")));
    }
    Ok(count)
}
impl Matrix {
    pub fn new(
        inputs: usize,
        outputs: usize,
        data: Vec<C>,
        limits: EvaluationLimits,
    ) -> Result<Self> {
        if data.len() != entries(inputs, outputs, limits)? {
            return Err(Error::ShapeMismatch);
        }
        Ok(Self {
            inputs,
            outputs,
            data,
        })
    }
    pub fn identity(qubits: usize, limits: EvaluationLimits) -> Result<Self> {
        let mut data = vec![C::ZERO; entries(qubits, qubits, limits)?];
        for diagonal in data.iter_mut().step_by(power_two(qubits)? + 1) {
            *diagonal = C::ONE;
        }
        Self::new(qubits, qubits, data, limits)
    }
    pub fn inputs(&self) -> usize {
        self.inputs
    }
    pub fn outputs(&self) -> usize {
        self.outputs
    }
    pub fn data(&self) -> &[C] {
        &self.data
    }
    pub fn get(&self, row: usize, column: usize) -> Option<C> {
        let rows = power_two(self.outputs).ok()?;
        let cols = power_two(self.inputs).ok()?;
        if row >= rows || column >= cols {
            return None;
        }
        self.data.get(row * cols + column).copied()
    }
    /// Exact conjugate transpose, with checked coefficient and resource bounds.
    pub fn adjoint(&self, limits: EvaluationLimits) -> Result<Self> {
        let count = entries(self.outputs, self.inputs, limits)?;
        if count > limits.max_work {
            return Err(Error::EvaluationLimit(Some("max_work")));
        }
        let rows = power_two(self.outputs)?;
        let columns = power_two(self.inputs)?;
        let mut data = vec![C::ZERO; count];
        for row in 0..rows {
            for column in 0..columns {
                data[column * rows + row] = self.data[row * columns + column].conjugate()?;
            }
        }
        Self::new(self.outputs, self.inputs, data, limits)
    }
    /// self after rhs; this operation composes algebraic maps without geometry.
    pub fn compose(&self, rhs: &Self, limits: EvaluationLimits) -> Result<Self> {
        if self.inputs != rhs.outputs {
            return Err(Error::ShapeMismatch);
        }
        let count = entries(rhs.inputs, self.outputs, limits)?;
        let inner = power_two(self.inputs)?;
        let work = count.checked_mul(inner);
        within(work, limits.max_work, "max_work", Error::EvaluationLimit)?;
        let rows = power_two(self.outputs)?;
        let cols = power_two(rhs.inputs)?;
        let mut data = vec![C::ZERO; count];
        for r in 0..rows {
            for c in 0..cols {
                for k in 0..inner {
                    data[r * cols + c] = data[r * cols + c].checked_add(
                        self.data[r * inner + k].checked_mul(rhs.data[k * cols + c])?,
                    )?;
                }
            }
        }
        Self::new(rhs.inputs, self.outputs, data, limits)
    }
    /// Kronecker product; self's boundary bits precede rhs's boundary bits.
    pub fn tensor(&self, rhs: &Self, limits: EvaluationLimits) -> Result<Self> {
        let inputs = self
            .inputs
            .checked_add(rhs.inputs)
            .ok_or(Error::EvaluationLimit(None))?;
        let outputs = self
            .outputs
            .checked_add(rhs.outputs)
            .ok_or(Error::EvaluationLimit(None))?;
        let count = entries(inputs, outputs, limits)?;
        if count > limits.max_work {
            return Err(Error::EvaluationLimit(Some("max_work")));
        }
        let ac = power_two(self.inputs)?;
        let bc = power_two(rhs.inputs)?;
        let ar = power_two(self.outputs)?;
        let br = power_two(rhs.outputs)?;
        let mut data = vec![C::ZERO; count];
        for r in 0..ar {
            for s in 0..br {
                for c in 0..ac {
                    for d in 0..bc {
                        data[(r * br + s) * (ac * bc) + c * bc + d] =
                            self.data[r * ac + c].checked_mul(rhs.data[s * bc + d])?;
                    }
                }
            }
        }
        Self::new(inputs, outputs, data, limits)
    }
}
struct PreparedNode {
    kind: NodeKind,
    phase: C,
    legs: Vec<usize>,
    boundary: Option<usize>,
}
fn node_value(
    n: &PreparedNode,
    assignment: usize,
    boundary: usize,
    boundary_count: usize,
) -> Result<C> {
    let bit = |j: usize| (assignment >> j) & 1;
    match n.kind {
        NodeKind::Boundary => {
            let slot = n.boundary.ok_or(Error::InvalidBoundary)?;
            Ok(
                if bit(n.legs[0]) == (boundary >> (boundary_count - 1 - slot)) & 1 {
                    C::ONE
                } else {
                    C::ZERO
                },
            )
        }
        NodeKind::Identity => Ok(if bit(n.legs[0]) == bit(n.legs[1]) {
            C::ONE
        } else {
            C::ZERO
        }),
        NodeKind::Hadamard => {
            if bit(n.legs[0]) & bit(n.legs[1]) == 1 {
                C::inv_sqrt_two().checked_neg()
            } else {
                Ok(C::inv_sqrt_two())
            }
        }
        NodeKind::ZSpider => {
            if n.legs.is_empty() {
                return C::ONE.checked_add(n.phase);
            }
            let first = bit(n.legs[0]);
            Ok(if n.legs.iter().any(|&j| bit(j) != first) {
                C::ZERO
            } else if first == 0 {
                C::ONE
            } else {
                n.phase
            })
        }
        NodeKind::XSpider => {
            let parity = n.legs.iter().fold(0, |acc, &j| acc ^ bit(j));
            let mut value = if parity == 0 {
                C::ONE.checked_add(n.phase)?
            } else {
                C::ONE.checked_sub(n.phase)?
            };
            for _ in &n.legs {
                value = value.checked_mul(C::inv_sqrt_two())?;
            }
            Ok(value)
        }
    }
}

/// Exact sum over edge-end bits. Plain/transport contractions identify end bits;
/// Hadamard edges contribute a normalized H. Transport forgets geometry only here.
/// This function never simplifies the graph or discards its scalar.
pub fn evaluate_reference(graph: &Graph, limits: EvaluationLimits) -> Result<Matrix> {
    graph.validate()?;
    let edge_count = graph.edges().count();
    if edge_count > limits.max_edges {
        return Err(Error::EvaluationLimit(Some("max_edges")));
    }
    let boundary_count = graph
        .inputs()
        .len()
        .checked_add(graph.outputs().len())
        .ok_or(Error::EvaluationLimit(None))?;
    let count = entries(graph.inputs().len(), graph.outputs().len(), limits)?;
    let bits = edge_count
        .checked_mul(2)
        .ok_or(Error::EvaluationLimit(None))?;
    let assignments = power_two(bits)?;
    // Weight includes all leg visits and phase checks, as well as each edge and node.
    let weight = graph
        .nodes()
        .count()
        .checked_add(
            edge_count
                .checked_mul(3)
                .ok_or(Error::EvaluationLimit(None))?,
        )
        .and_then(|w| w.checked_add(1))
        .ok_or(Error::EvaluationLimit(None))?;
    let work = assignments
        .checked_mul(count)
        .and_then(|w| w.checked_mul(weight));
    within(work, limits.max_work, "max_work", Error::EvaluationLimit)?;
    let mut legs: BTreeMap<NodeId, Vec<usize>> =
        graph.nodes().map(|(id, _)| (id, vec![])).collect();
    let mut kinds = vec![];
    for (j, (_, e)) in graph.edges().enumerate() {
        legs.get_mut(&e.endpoints[0])
            .ok_or(Error::UnknownNode)?
            .push(2 * j);
        legs.get_mut(&e.endpoints[1])
            .ok_or(Error::UnknownNode)?
            .push(2 * j + 1);
        kinds.push(e.kind);
    }
    let boundary_slots: BTreeMap<_, _> = graph
        .outputs()
        .iter()
        .chain(graph.inputs())
        .copied()
        .enumerate()
        .map(|(j, id)| (id, j))
        .collect();
    let mut nodes = vec![];
    for (id, n) in graph.nodes() {
        // Check all phases before evaluation, including zero scalar/zero components.
        let phase = if let Some(p) = n.phase {
            C::from_phase(p)?
        } else {
            C::ONE
        };
        nodes.push(PreparedNode {
            kind: n.kind,
            phase,
            legs: legs.remove(&id).ok_or(Error::UnknownNode)?,
            boundary: boundary_slots.get(&id).copied(),
        });
    }
    C::from_phase(graph.factor().phase)?;
    let mut data = vec![C::ZERO; count];
    for (boundary, entry) in data.iter_mut().enumerate() {
        for assignment in 0..assignments {
            let mut value = graph.scalar();
            for (j, kind) in kinds.iter().enumerate() {
                let a = (assignment >> (2 * j)) & 1;
                let b = (assignment >> (2 * j + 1)) & 1;
                let edge_value = if *kind == EdgeKind::Hadamard {
                    if a & b == 1 {
                        C::inv_sqrt_two().checked_neg()?
                    } else {
                        C::inv_sqrt_two()
                    }
                } else if a == b {
                    C::ONE
                } else {
                    C::ZERO
                };
                value = value.checked_mul(edge_value)?;
                if value == C::ZERO {
                    break;
                }
            }
            if value == C::ZERO {
                continue;
            }
            for node in &nodes {
                value =
                    value.checked_mul(node_value(node, assignment, boundary, boundary_count)?)?;
                if value == C::ZERO {
                    break;
                }
            }
            *entry = entry.checked_add(value)?;
        }
    }
    for value in &mut data {
        *value = graph.factor().apply_to_cyclotomic8(*value)?;
    }
    Matrix::new(graph.inputs().len(), graph.outputs().len(), data, limits)
}

pub use crate::contraction::evaluate;
