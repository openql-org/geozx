// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Exact local gate identities across disjoint-wire operations.
use crate::{
    Error, RationalPhase, Result,
    circuit::Gate,
    program::{Program, ProgramLimits},
};
mod commute;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CircuitCost {
    pub gates: usize,
    pub cnots: usize,
    /// Unit-duration ASAP depth with no device or transport constraints.
    pub depth: usize,
}
#[derive(Debug, Clone, PartialEq)]
pub struct LocalOptimization {
    pub program: Program,
    pub before: CircuitCost,
    pub after: CircuitCost,
    pub cancellations: usize,
    pub phase_merges: usize,
    pub basis_changes: usize,
}
fn wires(gate: Gate) -> (usize, Option<usize>) {
    match gate {
        Gate::H(q) | Gate::ZPhase { qubit: q, .. } | Gate::XPhase { qubit: q, .. } => (q, None),
        Gate::Cnot { control, target } => (control, Some(target)),
    }
}
/// Schedule in application order, synchronizing both wires of every CNOT.
pub fn circuit_cost(program: &Program) -> CircuitCost {
    let mut end = vec![0usize; program.qubits()];
    let mut depth = 0;
    for &gate in program.gates() {
        let (a, b) = wires(gate);
        let layer = 1 + end[a].max(b.map_or(0, |b| end[b]));
        end[a] = layer;
        if let Some(b) = b {
            end[b] = layer;
        }
        depth = depth.max(layer);
    }
    CircuitCost {
        gates: program.gates().len(),
        cnots: program.cnot_count(),
        depth,
    }
}
struct Frontier {
    gates: Vec<Option<Gate>>,
    stacks: Vec<Vec<usize>>,
}
impl Frontier {
    fn remove(&mut self, index: usize) {
        let (a, b) = wires(self.gates[index].take().unwrap());
        assert_eq!(self.stacks[a].pop(), Some(index));
        if let Some(b) = b {
            assert_eq!(self.stacks[b].pop(), Some(index));
        }
    }
    fn push(&mut self, gate: Gate) {
        let (a, b) = wires(gate);
        let i = self.gates.len();
        self.gates.push(Some(gate));
        self.stacks[a].push(i);
        if let Some(b) = b {
            self.stacks[b].push(i);
        }
    }
}
/// Reduce by exact cancellation, phase addition, and HPH, also through commuting gates.
/// Passes repeat while the gate count decreases. The complete scalar is retained.
pub fn optimize_local(program: &Program, limits: ProgramLimits) -> Result<LocalOptimization> {
    let mut report = reduce_adjacent(program, limits)?;
    while let Some((commuted, counts)) = commute::commute(&report.program, limits)? {
        let next = reduce_adjacent(&commuted, limits)?;
        report = LocalOptimization {
            before: report.before,
            cancellations: report.cancellations + counts.cancellations + next.cancellations,
            phase_merges: report.phase_merges + counts.merges + next.phase_merges,
            basis_changes: report.basis_changes + next.basis_changes,
            ..next
        };
    }
    Ok(report)
}
/// One linear pass in which every skipped operation acts on disjoint wires.
fn reduce_adjacent(program: &Program, limits: ProgramLimits) -> Result<LocalOptimization> {
    if program.qubits() > limits.max_qubits || program.gates().len() > limits.max_gates {
        return Err(Error::ProgramLimit);
    }
    let mut frontier = Frontier {
        gates: Vec::new(),
        stacks: vec![vec![]; program.qubits()],
    };
    let mut cancellations = 0;
    let mut phase_merges = 0;
    let mut basis_changes = 0;
    for &original in program.gates() {
        let mut gate = original;
        loop {
            if matches!(gate, Gate::ZPhase { phase, .. } | Gate::XPhase { phase, .. } if phase == RationalPhase::ZERO)
            {
                break;
            }
            let (a, b) = wires(gate);
            let Some(&index) = frontier.stacks[a].last() else {
                frontier.push(gate);
                break;
            };
            let previous = frontier.gates[index].unwrap();
            if gate == previous
                && matches!(gate, Gate::H(_) | Gate::Cnot { .. })
                && b.is_none_or(|b| frontier.stacks[b].last() == Some(&index))
            {
                frontier.remove(index);
                cancellations += 1;
                break;
            }
            let merged = match (previous, gate) {
                (Gate::ZPhase { phase: p, .. }, Gate::ZPhase { qubit, phase }) => {
                    Some(Gate::ZPhase {
                        qubit,
                        phase: p.checked_add(phase)?,
                    })
                }
                (Gate::XPhase { phase: p, .. }, Gate::XPhase { qubit, phase }) => {
                    Some(Gate::XPhase {
                        qubit,
                        phase: p.checked_add(phase)?,
                    })
                }
                _ => None,
            };
            if let Some(merged) = merged {
                frontier.remove(index);
                phase_merges += 1;
                gate = merged;
                continue;
            }
            if gate == Gate::H(a) && frontier.stacks[a].len() >= 2 {
                let earlier = frontier.stacks[a][frontier.stacks[a].len() - 2];
                if frontier.gates[earlier] == Some(Gate::H(a)) {
                    let conjugated = match previous {
                        Gate::ZPhase { qubit, phase } => Some(Gate::XPhase { qubit, phase }),
                        Gate::XPhase { qubit, phase } => Some(Gate::ZPhase { qubit, phase }),
                        _ => None,
                    };
                    if let Some(conjugated) = conjugated {
                        frontier.remove(index);
                        frontier.remove(earlier);
                        basis_changes += 1;
                        gate = conjugated;
                        continue;
                    }
                }
            }
            frontier.push(gate);
            break;
        }
    }
    let gates = frontier.gates.into_iter().flatten().collect();
    let mut result = Program::new(program.qubits(), gates, limits)?;
    result.multiply_scalar(program.scalar())?;
    result.inherit_factor(program);
    Ok(LocalOptimization {
        before: circuit_cost(program),
        after: circuit_cost(&result),
        program: result,
        cancellations,
        phase_merges,
        basis_changes,
    })
}
