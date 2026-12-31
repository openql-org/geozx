// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Fewer T gates by third-order identities between parity phases.
use crate::{
    Error, Result,
    circuit::Gate,
    net::is_clifford,
    phase_polynomial::{Bits, Budget, Phases, add, equal, monomials, reduce, synthesize, unit},
    program::{Program, ProgramLimits},
    rewrite::SemanticVerification,
};
use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy)]
pub struct TReductionOptions {
    pub limits: ProgramLimits,
    /// Word operations of search, synthesis, and comparison over all blocks. If they run out, the
    /// remaining blocks stay unchanged and `complete` is false.
    pub max_work: usize,
    /// Compare the phase polynomial and the linear map of every new block with those of
    /// the source. This is exact and needs no matrices.
    pub verify: bool,
}
impl Default for TReductionOptions {
    fn default() -> Self {
        Self {
            limits: ProgramLimits::default(),
            max_work: 100_000_000,
            verify: true,
        }
    }
}
#[derive(Debug, Clone)]
pub struct TReductionReport {
    pub program: Program,
    pub non_clifford_before: usize,
    pub non_clifford_after: usize,
    /// Blocks of CNOT and Z-phase gates between H and X-phase gates.
    pub blocks: usize,
    pub replaced_blocks: usize,
    pub complete: bool,
    pub semantics: SemanticVerification,
}
fn non_clifford(gates: &[Gate]) -> usize {
    let odd = |gate: &&Gate| match gate {
        Gate::ZPhase { phase, .. } | Gate::XPhase { phase, .. } => !is_clifford(*phase),
        _ => false,
    };
    gates.iter().filter(odd).count()
}
#[derive(Default)]
struct Layer {
    diagonal: Vec<Gate>,
    barriers: Vec<Gate>,
}
/// Move gates past gates on other wires so that every CNOT and Z phase joins the
/// earliest possible block. The order on each wire is unchanged.
fn layers(program: &Program) -> Vec<Layer> {
    let mut level = vec![0; program.qubits()];
    let mut layers: Vec<Layer> = vec![];
    for &gate in program.gates() {
        let index = match gate {
            Gate::Cnot { control, target } => level[control].max(level[target]),
            Gate::H(q) | Gate::ZPhase { qubit: q, .. } | Gate::XPhase { qubit: q, .. } => level[q],
        };
        if layers.len() <= index {
            layers.resize_with(index + 1, Layer::default);
        }
        match gate {
            Gate::Cnot { control, target } => {
                level[control] = index;
                level[target] = index;
                layers[index].diagonal.push(gate);
            }
            Gate::ZPhase { .. } => layers[index].diagonal.push(gate),
            Gate::H(q) | Gate::XPhase { qubit: q, .. } => {
                level[q] = index + 1;
                layers[index].barriers.push(gate);
            }
        }
    }
    layers
}
fn cost(gates: &[Gate]) -> (usize, usize, usize) {
    let cnots = gates.iter().filter(|g| matches!(g, Gate::Cnot { .. }));
    (non_clifford(gates), cnots.count(), gates.len())
}
/// Phases on input parities, and the input parity on every wire at the end.
fn action(gates: &[Gate], n: usize) -> Result<(Phases, Vec<Bits>)> {
    let mut rows: Vec<Bits> = (0..n).map(|q| unit(n, q)).collect();
    let mut phases = Phases::new();
    for gate in gates {
        match *gate {
            Gate::Cnot { control, target } => {
                let source = rows[control].clone();
                add(&mut rows[target], &source);
            }
            Gate::ZPhase { qubit, phase } => {
                let sum = phases.entry(rows[qubit].clone()).or_default();
                *sum = sum.checked_add(phase)?;
            }
            Gate::H(_) | Gate::XPhase { .. } => return Err(Error::InvalidProgram),
        }
    }
    Ok((phases, rows))
}
/// Compare two blocks as phase polynomials followed by linear maps.
fn verify(first: &[Gate], second: &[Gate], n: usize) -> Result<()> {
    let ((a, rows), (b, others)) = (action(first, n)?, action(second, n)?);
    if rows != others || !equal(&a, &b, n)? {
        return Err(Error::SemanticMismatch);
    }
    Ok(())
}
/// Replace every wire; the names are the wires in increasing order.
fn rename(gate: Gate, name: &mut dyn FnMut(usize) -> usize) -> Gate {
    match gate {
        Gate::Cnot { control, target } => Gate::Cnot {
            control: name(control),
            target: name(target),
        },
        Gate::ZPhase { qubit, phase } => Gate::ZPhase {
            qubit: name(qubit),
            phase,
        },
        other => other,
    }
}
/// Resynthesize one block on the wires that it uses, or keep it without enough work.
fn rebuild(gates: &[Gate], budget: &mut Budget, exact: bool) -> Result<(Vec<Gate>, bool)> {
    let mut wires = BTreeSet::new();
    for &gate in gates {
        rename(gate, &mut |q| {
            wires.insert(q);
            q
        });
    }
    let names: Vec<_> = wires.into_iter().collect();
    let n = names.len();
    let mut local = |q| names.partition_point(|&name| name < q);
    let source: Vec<_> = gates.iter().map(|&gate| rename(gate, &mut local)).collect();
    let (phases, rows) = action(&source, n)?;
    // The search may use half of the work, so its result can still be synthesized.
    let mut search = Budget(budget.0.div_ceil(2));
    let reserved = budget.0 - search.0;
    let (reduced, complete) = reduce(&phases, n, &mut search)?;
    budget.0 = reserved + search.0;
    let comparison = [&phases, &reduced].map(|p| monomials(p, n, 3));
    let comparison = comparison[0].saturating_add(comparison[1]);
    let result = synthesize(&reduced, rows, budget);
    let Some(gates) = result.filter(|_| !exact || budget.spend(comparison)) else {
        return Ok((gates.to_vec(), false));
    };
    if exact {
        verify(&source, &gates, n)?;
    }
    let restored = gates
        .into_iter()
        .map(|gate| rename(gate, &mut |q| names[q]));
    Ok((restored.collect(), complete))
}
/// Reduce phases inside CNOT and Z-phase blocks. A block is replaced only if its cost,
/// ordered by non-Clifford phases, CNOT gates, and then all gates, decreases. CNOT gates
/// can therefore increase only together with a lower phase count.
pub fn reduce_t_count(program: &Program, options: TReductionOptions) -> Result<TReductionReport> {
    let limits = options.limits;
    if program.qubits() > limits.max_qubits || program.gates().len() > limits.max_gates {
        return Err(Error::ProgramLimit);
    }
    let exact = options.verify;
    let mut budget = Budget(options.max_work);
    let mut gates = vec![];
    let (mut blocks, mut replaced_blocks, mut complete) = (0, 0, true);
    for layer in layers(program) {
        if !layer.diagonal.is_empty() {
            blocks += 1;
            let (candidate, finished) = rebuild(&layer.diagonal, &mut budget, exact)?;
            complete &= finished;
            if cost(&candidate) < cost(&layer.diagonal) {
                replaced_blocks += 1;
                gates.extend(candidate);
            } else {
                gates.extend(layer.diagonal);
            }
        }
        gates.extend(layer.barriers);
    }
    let mut result = Program::new(program.qubits(), gates, limits)?;
    result.multiply_scalar(program.scalar())?;
    result.inherit_factor(program);
    Ok(TReductionReport {
        non_clifford_before: non_clifford(program.gates()),
        non_clifford_after: non_clifford(result.gates()),
        program: result,
        blocks,
        replaced_blocks,
        complete,
        semantics: if exact {
            SemanticVerification::Exact
        } else {
            SemanticVerification::NotRequested
        },
    })
}

#[cfg(test)]
#[path = "../../tests/unit/t_reduction.rs"]
mod tests;
