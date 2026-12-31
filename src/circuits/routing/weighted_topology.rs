// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::{CouplingLimits, CouplingMap};
use crate::{Error, Result, circuit::Gate, program::Program};
use std::collections::BTreeMap;

/// Nonnegative integer costs for native CNOT arcs and a uniform Hadamard cost.
/// Costs are abstract additive units, not probabilities or Euclidean distances.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WeightedCouplingMap {
    pub(super) map: CouplingMap,
    costs: BTreeMap<(usize, usize), u64>,
    hadamard_cost: u64,
}
impl WeightedCouplingMap {
    pub fn new(
        qubits: usize,
        edges: &[(usize, usize, u64)],
        hadamard_cost: u64,
        limits: CouplingLimits,
    ) -> Result<Self> {
        Self::build(qubits, edges, hadamard_cost, limits, true)
    }
    pub fn new_directed(
        qubits: usize,
        arcs: &[(usize, usize, u64)],
        hadamard_cost: u64,
        limits: CouplingLimits,
    ) -> Result<Self> {
        Self::build(qubits, arcs, hadamard_cost, limits, false)
    }
    fn build(
        qubits: usize,
        edges: &[(usize, usize, u64)],
        hadamard_cost: u64,
        limits: CouplingLimits,
        undirected: bool,
    ) -> Result<Self> {
        if qubits > limits.max_qubits || edges.len() > limits.max_edges {
            return Err(Error::RoutingLimit);
        }
        let pairs: Vec<_> = edges.iter().map(|&(a, b, _)| (a, b)).collect();
        let map = if undirected {
            CouplingMap::new(qubits, &pairs, limits)?
        } else {
            CouplingMap::new_directed(qubits, &pairs, limits)?
        };
        let mut costs = BTreeMap::new();
        for &(a, b, cost) in edges {
            for key in [(a, b), (b, a)]
                .into_iter()
                .take(if undirected { 2 } else { 1 })
            {
                costs
                    .entry(key)
                    .and_modify(|old: &mut u64| *old = (*old).min(cost))
                    .or_insert(cost);
            }
        }
        Ok(Self {
            map,
            costs,
            hadamard_cost,
        })
    }
    pub fn coupling(&self) -> &CouplingMap {
        &self.map
    }
    pub fn hadamard_cost(&self) -> u64 {
        self.hadamard_cost
    }
    pub fn native_cnot_cost(&self, control: usize, target: usize) -> Option<u64> {
        self.costs.get(&(control, target)).copied()
    }
    /// Cheapest logical CNOT cost, allowing the exact reverse-direction H identity.
    pub fn logical_cnot_cost(&self, control: usize, target: usize) -> Result<u128> {
        Ok(self.cnot_plan(control, target)?.0)
    }
    /// Cost of an already native program; ZPhase and XPhase have zero weight.
    pub fn program_cost(&self, program: &Program) -> Result<u128> {
        if program.qubits() != self.map.qubits() {
            return Err(Error::ShapeMismatch);
        }
        let mut sum = 0u128;
        for &gate in program.gates() {
            let value = match gate {
                Gate::H(_) => self.hadamard_cost as u128,
                Gate::Cnot { control, target } => {
                    self.native_cnot_cost(control, target)
                        .ok_or(Error::NoRoute)? as u128
                }
                _ => 0,
            };
            sum = sum.checked_add(value).ok_or(Error::ArithmeticOverflow)?;
        }
        Ok(sum)
    }
    /// Returns cost and whether the exact four-H reverse-direction identity is used.
    pub(super) fn cnot_plan(&self, a: usize, b: usize) -> Result<(u128, bool)> {
        let forward = self.native_cnot_cost(a, b).map(u128::from);
        let reverse = self
            .native_cnot_cost(b, a)
            .map(|c| c as u128 + 4 * self.hadamard_cost as u128);
        match (forward, reverse) {
            (Some(a), Some(b)) if b < a => Ok((b, true)),
            (Some(a), _) => Ok((a, false)),
            (None, Some(b)) => Ok((b, true)),
            (None, None) => Err(Error::NoRoute),
        }
    }
    /// Both three-CNOT decompositions are exact; prefer the cheaper repeated direction.
    pub(super) fn swap_plan(&self, a: usize, b: usize) -> Result<(u128, bool)> {
        let ab = self.cnot_plan(a, b)?.0;
        let ba = self.cnot_plan(b, a)?.0;
        Ok(if ba < ab {
            (2 * ba + ab, true)
        } else {
            (2 * ab + ba, false)
        })
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/weighted_topology.rs"]
mod tests;
