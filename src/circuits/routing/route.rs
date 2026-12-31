// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::{CouplingMap, RoutingOptions, RoutingReport, RoutingVerificationBasis};
use crate::{
    Error, Result,
    circuit::Gate,
    program::Program,
    rewrite::{SemanticVerification, Verification},
};
use std::collections::VecDeque;

pub(super) struct Builder {
    pub(super) gates: Vec<Gate>,
    pub(super) remaining: usize,
    pub(super) options: RoutingOptions,
    pub(super) swaps: usize,
    pub(super) direction_reversals: usize,
}
impl Builder {
    pub(super) fn new(options: RoutingOptions) -> Self {
        Self {
            gates: vec![],
            remaining: options.max_work,
            options,
            swaps: 0,
            direction_reversals: 0,
        }
    }
    pub(super) fn finish(self, program: &Program) -> Result<RoutingReport> {
        let mut result = Program::new(program.qubits(), self.gates, self.options.limits)?;
        result.multiply_scalar(program.scalar())?;
        result.inherit_factor(program);
        let (semantics, verification_basis) = verify(program, &result, self.options.verification)?;
        Ok(RoutingReport {
            cnot_before: program.cnot_count(),
            cnot_after: result.cnot_count(),
            swaps: self.swaps,
            direction_reversals: self.direction_reversals,
            added_hadamards: 4 * self.direction_reversals,
            work_consumed: self.options.max_work - self.remaining,
            program: result,
            semantics,
            verification_basis,
        })
    }

    pub(super) fn charge(&mut self, cost: usize) -> Result<()> {
        self.remaining = self
            .remaining
            .checked_sub(cost)
            .ok_or(Error::RoutingLimit)?;
        Ok(())
    }
    pub(super) fn emit(&mut self, gate: Gate) -> Result<()> {
        if self.gates.len() == self.options.limits.max_gates {
            return Err(Error::ProgramLimit);
        }
        self.charge(1)?;
        self.gates.push(gate);
        Ok(())
    }
    pub(super) fn cnot(&mut self, map: &CouplingMap, control: usize, target: usize) -> Result<()> {
        if map.allows(control, target) {
            return self.emit(Gate::Cnot { control, target });
        }
        if !map.allows(target, control) {
            return Err(Error::NoRoute);
        }
        self.reversed_cnot(control, target)
    }
    pub(super) fn reversed_cnot(&mut self, control: usize, target: usize) -> Result<()> {
        // (H tensor H) CX(target,control) (H tensor H) = CX(control,target).
        for gate in [
            Gate::H(control),
            Gate::H(target),
            Gate::Cnot {
                control: target,
                target: control,
            },
            Gate::H(control),
            Gate::H(target),
        ] {
            self.emit(gate)?;
        }
        self.direction_reversals += 1;
        Ok(())
    }
    pub(super) fn swap(&mut self, map: &CouplingMap, a: usize, b: usize) -> Result<()> {
        for (control, target) in [(a, b), (b, a), (a, b)] {
            self.cnot(map, control, target)?;
        }
        self.swaps += 1;
        Ok(())
    }
    fn path(&mut self, map: &CouplingMap, source: usize, target: usize) -> Result<Vec<usize>> {
        let n = map.qubits();
        // Bound allocation and reconstruction before allocating a predecessor table.
        self.charge(n.checked_mul(2).ok_or(Error::RoutingLimit)?)?;
        let mut parent = vec![usize::MAX; n];
        parent[source] = source;
        let mut queue = VecDeque::from([source]);
        while let Some(a) = queue.pop_front() {
            for &b in &map.adjacency[a] {
                self.charge(1)?;
                if parent[b] != usize::MAX {
                    continue;
                }
                parent[b] = a;
                if b == target {
                    let mut path = vec![target];
                    while *path.last().unwrap() != source {
                        path.push(parent[*path.last().unwrap()]);
                    }
                    path.reverse();
                    return Ok(path);
                }
                queue.push_back(b);
            }
        }
        Err(Error::NoRoute)
    }
}

fn verify(
    source: &Program,
    result: &Program,
    verification: Verification,
) -> Result<(SemanticVerification, RoutingVerificationBasis)> {
    Ok(match verification {
        Verification::NotRequested => (
            SemanticVerification::NotRequested,
            RoutingVerificationBasis::NotRequested,
        ),
        Verification::Exact(_) if source == result => (
            SemanticVerification::Exact,
            RoutingVerificationBasis::Unchanged,
        ),
        Verification::Exact(limits) => {
            let shared = source.compare_exact(result, limits)?;
            (
                SemanticVerification::Exact,
                if shared {
                    RoutingVerificationBasis::ExactMatrixWithSharedFactor
                } else {
                    RoutingVerificationBasis::ExactMatrix
                },
            )
        }
    })
}

/// Route each remote CNOT by moving its control to the target's neighborhood,
/// applying CNOT, then undoing every SWAP. All logical wire positions are restored.
pub fn route(
    program: &Program,
    map: &CouplingMap,
    options: RoutingOptions,
) -> Result<RoutingReport> {
    if program.qubits() != map.qubits() {
        return Err(Error::ShapeMismatch);
    }
    if program.qubits() > options.limits.max_qubits
        || program.gates().len() > options.limits.max_gates
    {
        return Err(Error::ProgramLimit);
    }
    let mut builder = Builder::new(options);
    for &gate in program.gates() {
        builder.charge(1)?;
        if let Gate::Cnot { control, target } = gate {
            builder.charge(map.adjacency[control].len())?;
            if map.adjacency[control].binary_search(&target).is_err() {
                let path = builder.path(map, control, target)?;
                let moves = &path[..path.len() - 1];
                for pair in moves.windows(2) {
                    builder.swap(map, pair[0], pair[1])?;
                }
                builder.cnot(map, path[path.len() - 2], target)?;
                for pair in moves.windows(2).rev() {
                    builder.swap(map, pair[0], pair[1])?;
                }
                continue;
            }
            builder.cnot(map, control, target)?;
            continue;
        }
        builder.emit(gate)?;
    }
    builder.finish(program)
}

#[cfg(test)]
#[path = "../../../tests/unit/routing.rs"]
mod tests;
