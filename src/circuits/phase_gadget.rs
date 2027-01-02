// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Exact parity-phase gadgets and CNOT/Z-phase block optimization.
use crate::{
    Error, RationalPhase as P, Result,
    circuit::Gate,
    program::{Program, ProgramLimits},
    rewrite::{SemanticVerification, Verification},
};
use std::collections::{BTreeMap, BTreeSet};
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhaseGadget {
    qubits: Vec<usize>,
    phase: P,
}
impl PhaseGadget {
    pub fn new(qubits: Vec<usize>, phase: P, qubit_count: usize) -> Result<Self> {
        let unique: BTreeSet<_> = qubits.iter().copied().collect();
        if unique.is_empty()
            || unique.len() != qubits.len()
            || unique.iter().any(|&q| q >= qubit_count)
        {
            return Err(Error::InvalidPhaseGadget);
        }
        Ok(Self {
            qubits: unique.into_iter().collect(),
            phase,
        })
    }
    pub fn qubits(&self) -> &[usize] {
        &self.qubits
    }
    pub fn phase(&self) -> P {
        self.phase
    }
    /// exp(i*pi*phase*(xor of the selected computational-basis bits)).
    pub fn gates(&self, max_gates: usize) -> Result<Vec<Gate>> {
        let mut sink = Sink {
            gates: vec![],
            limit: max_gates,
        };
        if self.phase == P::ZERO {
            return Ok(sink.gates);
        }
        let target = self.qubits[0];
        for &control in &self.qubits[1..] {
            sink.push(Gate::Cnot { control, target })?;
        }
        sink.push(Gate::ZPhase {
            qubit: target,
            phase: self.phase,
        })?;
        for &control in self.qubits[1..].iter().rev() {
            sink.push(Gate::Cnot { control, target })?;
        }
        Ok(sink.gates)
    }
}
/// Candidate acceptance policy; counts exclude the explicit global scalar.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum PhaseOptimizationPolicy {
    /// Keep the input if CNOT count grows or no gate/T-count improvement occurs.
    #[default]
    NonIncreasingCnot,
    /// Accept resynthesis even when its gate counts increase.
    Always,
    /// Prefer T count, then CNOT count, then total gate count.
    TCountThenCnot,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PhaseOptimizationDecision {
    Applied,
    KeptOriginal,
}
#[derive(Debug, Clone, Copy)]
pub struct PhaseOptimizationOptions {
    pub limits: ProgramLimits,
    pub max_work: usize,
    pub policy: PhaseOptimizationPolicy,
    pub verification: Verification,
}
impl Default for PhaseOptimizationOptions {
    fn default() -> Self {
        Self {
            limits: ProgramLimits::default(),
            max_work: 10_000_000,
            policy: PhaseOptimizationPolicy::default(),
            verification: Verification::default(),
        }
    }
}
#[derive(Debug, Clone)]
pub struct PhaseOptimizationReport {
    pub program: Program,
    pub blocks: usize,
    pub merged_phases: usize,
    pub t_count_before: Option<usize>,
    pub t_count_after: Option<usize>,
    pub semantics: SemanticVerification,
    pub cnot_count_before: usize,
    pub cnot_count_after: usize,
    pub candidate_cnot_count: Option<usize>,
    pub candidate_t_count: Option<usize>,
    pub decision: PhaseOptimizationDecision,
    pub block_reports: Vec<PhaseBlockReport>,
    pub verification_basis: PhaseVerificationBasis,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PhaseVerificationBasis {
    Unchanged,
    ExactMatrix,
    ExactMatrixWithSharedFactor,
    NotRequested,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PhaseBlockDecision {
    Applied,
    KeptOriginal,
    CandidateGateLimit,
}
#[derive(Debug, Clone)]
pub struct PhaseBlockReport {
    /// Half-open gate range in the input program.
    pub input_range: std::ops::Range<usize>,
    pub decision: PhaseBlockDecision,
    pub cnot_count_before: usize,
    pub cnot_count_after: usize,
    pub t_count_before: Option<usize>,
    pub t_count_after: Option<usize>,
    /// None when candidate construction reached its gate budget.
    pub candidate_cnot_count: Option<usize>,
    pub candidate_t_count: Option<usize>,
    pub candidate_gate_count: Option<usize>,
}
#[derive(Clone, Copy)]
struct Cost {
    gates: usize,
    cnot: usize,
    t: Option<usize>,
}
impl Cost {
    fn new(gates: &[Gate]) -> Self {
        Self {
            gates: gates.len(),
            cnot: gates
                .iter()
                .filter(|g| matches!(g, Gate::Cnot { .. }))
                .count(),
            t: Program::count_t(gates),
        }
    }
    fn accepts(self, after: Self, policy: PhaseOptimizationPolicy) -> bool {
        let before_cost = (self.cnot, self.gates);
        let after_cost = (after.cnot, after.gates);
        match policy {
            PhaseOptimizationPolicy::Always => true,
            PhaseOptimizationPolicy::NonIncreasingCnot => {
                after.cnot <= self.cnot
                    && (matches!((self.t, after.t), (Some(a), Some(b)) if b < a)
                        || after_cost < before_cost)
            }
            PhaseOptimizationPolicy::TCountThenCnot => match (self.t, after.t) {
                (Some(a), Some(b)) => (b, after_cost) < (a, before_cost),
                _ => after_cost < before_cost,
            },
        }
    }
}
struct Sink {
    gates: Vec<Gate>,
    limit: usize,
}
impl Sink {
    fn push(&mut self, gate: Gate) -> Result<()> {
        if self.gates.len() == self.limit {
            return Err(Error::ProgramLimit(Some("max_gates")));
        }
        self.gates.push(gate);
        Ok(())
    }
}
struct Work(usize);
impl Work {
    fn charge(&mut self, n: usize) -> Result<()> {
        self.0 = self
            .0
            .checked_sub(n)
            .ok_or(Error::ProgramLimit(Some("max_work")))?;
        Ok(())
    }
}
fn xor_row(rows: &mut [Vec<bool>], control: usize, target: usize, work: &mut Work) -> Result<()> {
    work.charge(rows.len())?;
    let (source, destination) = if control < target {
        let (before, after) = rows.split_at_mut(target);
        (&before[control], &mut after[0])
    } else {
        let (before, after) = rows.split_at_mut(control);
        (&after[0], &mut before[target])
    };
    for (bit, &source_bit) in destination.iter_mut().zip(source) {
        *bit ^= source_bit;
    }
    Ok(())
}
// None means candidate storage is exhausted; work/arithmetic failures remain errors.
fn block(qubits: usize, gates: &[Gate], sink: &mut Sink, work: &mut Work) -> Result<Option<usize>> {
    work.charge(
        qubits
            .checked_mul(qubits)
            .ok_or(Error::ProgramLimit(None))?,
    )?;
    let mut rows: Vec<Vec<bool>> = (0..qubits)
        .map(|r| (0..qubits).map(|c| r == c).collect())
        .collect();
    let mut phases: BTreeMap<Vec<bool>, P> = BTreeMap::new();
    let mut merged = 0;
    for gate in gates {
        work.charge(1)?;
        match *gate {
            Gate::Cnot { control, target } => xor_row(&mut rows, control, target, work)?,
            Gate::ZPhase { qubit, phase } => {
                work.charge(qubits)?;
                let parity = rows[qubit].clone();
                if let Some(previous) = phases.get_mut(&parity) {
                    *previous = previous.checked_add(phase)?;
                    merged += 1;
                } else {
                    phases.insert(parity, phase);
                }
            }
            _ => return Err(Error::InvalidProgram),
        }
    }
    for (parity, phase) in phases {
        let support = parity
            .iter()
            .enumerate()
            .filter_map(|(q, &bit)| bit.then_some(q))
            .collect();
        let gadget = PhaseGadget::new(support, phase, qubits)?;
        let needed = if phase == P::ZERO {
            0
        } else {
            2 * (gadget.qubits.len() - 1) + 1
        };
        if needed > sink.limit - sink.gates.len() {
            return Ok(None);
        }
        for gate in gadget.gates(sink.limit - sink.gates.len())? {
            sink.push(gate)?;
        }
    }
    // Record row operations reducing the final invertible linear map to I.
    // Reversing those self-inverse CNOTs realizes that map after the phases.
    let mut elimination = Sink {
        gates: vec![],
        limit: sink.limit - sink.gates.len(),
    };
    for col in 0..qubits {
        work.charge(qubits)?;
        let pivot = (col..qubits)
            .find(|&row| rows[row][col])
            .ok_or(Error::InvalidProgram)?;
        if pivot != col {
            for (control, target) in [(pivot, col), (col, pivot), (pivot, col)] {
                if elimination.gates.len() == elimination.limit {
                    return Ok(None);
                }
                xor_row(&mut rows, control, target, work)?;
                elimination.push(Gate::Cnot { control, target })?;
            }
        }
        for row in 0..qubits {
            if row != col && rows[row][col] {
                if elimination.gates.len() == elimination.limit {
                    return Ok(None);
                }
                xor_row(&mut rows, col, row, work)?;
                elimination.push(Gate::Cnot {
                    control: col,
                    target: row,
                })?;
            }
        }
    }
    for gate in elimination.gates.into_iter().rev() {
        sink.push(gate)?;
    }
    Ok(Some(merged))
}
/// Optimize maximal CNOT/ZPhase blocks; H and XPhase remain explicit barriers.
pub fn optimize_phase_blocks(
    program: &Program,
    options: PhaseOptimizationOptions,
) -> Result<PhaseOptimizationReport> {
    options
        .limits
        .check(program.qubits(), program.gates().len())?;
    let mut sink = Sink {
        gates: vec![],
        limit: options.limits.max_gates,
    };
    let mut work = Work(options.max_work);
    let mut index = 0;
    let mut block_reports = vec![];
    let mut merged_phases = 0;
    let mut candidate_cnot_count = Some(0usize);
    let mut candidate_t_count = Some(0usize);
    while index < program.gates().len() {
        if matches!(
            program.gates()[index],
            Gate::Cnot { .. } | Gate::ZPhase { .. }
        ) {
            let end = program.gates()[index..]
                .iter()
                .position(|gate| !matches!(gate, Gate::Cnot { .. } | Gate::ZPhase { .. }))
                .map_or(program.gates().len(), |j| index + j);
            let original = &program.gates()[index..end];
            let before = Cost::new(original);
            // Reserve every unprocessed original gate, so each fallback remains feasible.
            let mut candidate = Sink {
                gates: vec![],
                limit: sink.limit - sink.gates.len() - (program.gates().len() - end),
            };
            let merged = block(program.qubits(), original, &mut candidate, &mut work)?;
            let proposed = merged.map(|_| Cost::new(&candidate.gates));
            let decision = match proposed {
                None => PhaseBlockDecision::CandidateGateLimit,
                Some(after)
                    if before.accepts(after, options.policy) && candidate.gates != original =>
                {
                    PhaseBlockDecision::Applied
                }
                Some(_) => PhaseBlockDecision::KeptOriginal,
            };
            let after = if decision == PhaseBlockDecision::Applied {
                merged_phases += merged.unwrap();
                let after = proposed.unwrap();
                sink.gates.extend(candidate.gates);
                after
            } else {
                sink.gates.extend_from_slice(original);
                before
            };
            candidate_cnot_count = candidate_cnot_count
                .zip(proposed)
                .and_then(|(sum, cost)| sum.checked_add(cost.cnot));
            candidate_t_count = candidate_t_count
                .zip(proposed.and_then(|cost| cost.t))
                .and_then(|(sum, count)| sum.checked_add(count));
            block_reports.push(PhaseBlockReport {
                input_range: index..end,
                decision,
                cnot_count_before: before.cnot,
                cnot_count_after: after.cnot,
                t_count_before: before.t,
                t_count_after: after.t,
                candidate_cnot_count: proposed.map(|cost| cost.cnot),
                candidate_t_count: proposed.and_then(|cost| cost.t),
                candidate_gate_count: proposed.map(|cost| cost.gates),
            });
            index = end;
        } else {
            work.charge(1)?;
            let gate = program.gates()[index];
            candidate_t_count = candidate_t_count
                .zip(Program::count_t(&[gate]))
                .and_then(|(sum, count)| sum.checked_add(count));
            sink.push(gate)?;
            index += 1;
        }
    }
    let mut optimized = Program::new(program.qubits(), sink.gates, options.limits)?;
    optimized.multiply_scalar(program.scalar())?;
    optimized.inherit_factor(program);
    let unchanged = optimized == *program;
    let decision = if unchanged {
        PhaseOptimizationDecision::KeptOriginal
    } else {
        PhaseOptimizationDecision::Applied
    };
    let (semantics, verification_basis) = match options.verification {
        Verification::Exact(_) if unchanged => (
            SemanticVerification::Exact,
            PhaseVerificationBasis::Unchanged,
        ),
        Verification::Exact(limits) => {
            let shared = program.compare_exact(&optimized, limits)?;
            (
                SemanticVerification::Exact,
                if shared {
                    PhaseVerificationBasis::ExactMatrixWithSharedFactor
                } else {
                    PhaseVerificationBasis::ExactMatrix
                },
            )
        }
        Verification::NotRequested => (
            SemanticVerification::NotRequested,
            PhaseVerificationBasis::NotRequested,
        ),
    };
    Ok(PhaseOptimizationReport {
        cnot_count_before: program.cnot_count(),
        cnot_count_after: optimized.cnot_count(),
        candidate_cnot_count,
        candidate_t_count,
        decision,
        blocks: block_reports.len(),
        block_reports,
        verification_basis,
        t_count_before: program.t_count(),
        t_count_after: optimized.t_count(),
        program: optimized,
        merged_phases,
        semantics,
    })
}

#[cfg(test)]
#[path = "../../tests/unit/phase_gadget.rs"]
mod tests;
