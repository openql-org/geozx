// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use crate::error::within;
use crate::{Error, Result};

#[derive(Debug, Clone, Copy)]
pub struct CouplingLimits {
    pub max_qubits: usize,
    pub max_edges: usize,
}
impl CouplingLimits {
    pub(super) fn check(&self, qubits: usize, edges: usize) -> Result<()> {
        let limit = Error::RoutingLimit;
        within(Some(qubits), self.max_qubits, "max_qubits", limit)?;
        within(Some(edges), self.max_edges, "max_edges", limit)?;
        Ok(())
    }
}
impl Default for CouplingLimits {
    fn default() -> Self {
        Self {
            max_qubits: 1024,
            max_edges: 16384,
        }
    }
}
/// Validated native CNOT directions and their underlying weak connectivity.
/// This combinatorial topology carries no Euclidean site or transport semantics.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CouplingMap {
    pub(super) adjacency: Vec<Vec<usize>>,
    outgoing: Vec<Vec<usize>>,
}
impl CouplingMap {
    /// Duplicate/reversed edges are accepted and canonicalized; loops are invalid.
    pub fn new(qubits: usize, edges: &[(usize, usize)], limits: CouplingLimits) -> Result<Self> {
        Self::build(qubits, edges, limits, true)
    }
    /// Each pair (control, target) permits only that native CNOT direction.
    /// Duplicate arcs are canonicalized; opposite arcs remain independent.
    pub fn new_directed(
        qubits: usize,
        arcs: &[(usize, usize)],
        limits: CouplingLimits,
    ) -> Result<Self> {
        Self::build(qubits, arcs, limits, false)
    }
    fn build(
        qubits: usize,
        edges: &[(usize, usize)],
        limits: CouplingLimits,
        undirected: bool,
    ) -> Result<Self> {
        limits.check(qubits, edges.len())?;
        let mut adjacency = vec![vec![]; qubits];
        let mut outgoing = vec![vec![]; qubits];
        for &(a, b) in edges {
            if a >= qubits || b >= qubits || a == b {
                return Err(Error::InvalidQubit);
            }
            outgoing[a].push(b);
            if undirected {
                outgoing[b].push(a);
            }
            adjacency[a].push(b);
            adjacency[b].push(a);
        }
        for neighbors in adjacency.iter_mut().chain(outgoing.iter_mut()) {
            neighbors.sort_unstable();
            neighbors.dedup();
        }
        Ok(Self {
            adjacency,
            outgoing,
        })
    }
    pub fn qubits(&self) -> usize {
        self.adjacency.len()
    }
    /// Whether a native CNOT is allowed in this direction.
    /// Invalid or identical endpoints have no coupling.
    pub fn allows(&self, a: usize, b: usize) -> bool {
        self.outgoing
            .get(a)
            .is_some_and(|neighbors| neighbors.binary_search(&b).is_ok())
    }
}
