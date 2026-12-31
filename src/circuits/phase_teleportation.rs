// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Merge phases of a gate program that a ZX reduction proves to act together.
//!
//! The Clifford structure of the program is unchanged, so no circuit extraction is
//! needed. Only the values of phase gates and the global phase are rewritten.
use crate::{
    EvaluationLimits, GlobalFactor, RationalPhase as P, Result,
    circuit::Gate,
    diagram::DiagramLimits,
    net::{Level, Net, PhaseGroups, Tag, is_clifford},
    program::{Program, ProgramLimits},
    rewrite::{SemanticVerification, StopReason, Verification},
};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy)]
pub struct TeleportationOptions {
    pub limits: ProgramLimits,
    /// Edge changes and spider visits in the reduction.
    pub max_work: usize,
    pub verification: Verification,
}
impl Default for TeleportationOptions {
    fn default() -> Self {
        Self {
            limits: ProgramLimits::default(),
            max_work: 1_000_000_000,
            verification: Verification::Exact(EvaluationLimits::default()),
        }
    }
}
#[derive(Debug, Clone)]
pub struct TeleportationReport {
    pub program: Program,
    /// Phase gates whose angle is not a multiple of pi/2.
    pub non_clifford_before: usize,
    pub non_clifford_after: usize,
    /// StepLimit means that some mergeable phases may remain separate.
    pub stop: StopReason,
    pub semantics: SemanticVerification,
}

fn phase(gate: &Gate) -> Option<P> {
    match gate {
        Gate::ZPhase { phase, .. } | Gate::XPhase { phase, .. } => Some(*phase),
        _ => None,
    }
}
pub(crate) fn non_clifford(program: &Program) -> usize {
    let phases = program.gates().iter().filter_map(phase);
    phases.filter(|&p| !is_clifford(p)).count()
}
fn times(phase: P, count: i128) -> Result<P> {
    let numerator = phase
        .numerator()
        .checked_mul(count)
        .ok_or(crate::Error::ArithmeticOverflow)?;
    P::new(numerator, phase.denominator())
}
/// New phases for the tagged gates, with the compensating global phase.
fn redistribute(old: &BTreeMap<usize, P>, groups: &PhaseGroups) -> Result<(BTreeMap<usize, P>, P)> {
    let mut new = old.clone();
    for tag in &groups.unused {
        new.insert(tag.source, P::ZERO);
    }
    for group in &groups.fixed {
        let mut sum = P::ZERO;
        for tag in group {
            let value = old[&tag.source];
            sum = sum.checked_add(if tag.negated { value.negated() } else { value })?;
            new.insert(tag.source, P::ZERO);
        }
        let first = group.iter().min_by_key(|tag| tag.source);
        new.extend(first.map(|t| (t.source, if t.negated { sum.negated() } else { sum })));
    }
    let mut global = P::ZERO;
    for (source, &count) in &groups.global {
        let change = old[source].checked_add(new[source].negated())?;
        global = global.checked_add(times(change, count)?)?;
    }
    Ok((new, global))
}

/// Collect every group of proven-equivalent phases in its first gate and drop the
/// others. The number of non-Clifford phase gates never increases.
pub fn teleport_phases(
    source: &Program,
    options: TeleportationOptions,
) -> Result<TeleportationReport> {
    // Construction is bounded by the gates of the validated program.
    let limits = DiagramLimits {
        max_vertices: usize::MAX,
    };
    let graph = source.to_diagram(limits)?.to_factored_graph()?;
    // Construction allocates nodes in gate order, and only phase gates create spiders
    // with these phases, so the two filtered sequences correspond.
    let phases = source.gates().iter().enumerate();
    let gates = phases.filter_map(|(k, gate)| Some((k, phase(gate).filter(|&p| !is_clifford(p))?)));
    let nodes = graph
        .nodes()
        .filter(|(_, n)| n.phase.is_some_and(|p| !is_clifford(p)));
    let old: BTreeMap<_, _> = gates.collect();
    let tags: BTreeMap<_, _> = nodes
        .zip(old.keys())
        .map(|((id, _), &source)| {
            let negated = false;
            (id, vec![Tag { source, negated }])
        })
        .collect();
    let mut net = Net::new(&graph, tags, options.max_work)?;
    let stop = net.simplify(Level::Full, usize::MAX)?;
    let groups = net.into_groups();
    let (new, global) = redistribute(&old, &groups)?;
    let mut result = Vec::with_capacity(source.gates().len());
    for (k, &gate) in source.gates().iter().enumerate() {
        let value = new.get(&k).copied();
        result.push(match (gate, value) {
            (_, Some(P::ZERO)) => continue,
            (Gate::ZPhase { qubit, .. }, Some(phase)) => Gate::ZPhase { qubit, phase },
            (Gate::XPhase { qubit, .. }, Some(phase)) => Gate::XPhase { qubit, phase },
            _ => gate,
        });
    }
    let mut program = Program::new(source.qubits(), result, options.limits)?;
    program.multiply_scalar(source.scalar())?;
    program.multiply_factor(source.factor())?;
    program.multiply_factor(GlobalFactor {
        sqrt2_power: 0,
        phase: global,
    })?;
    let semantics = match options.verification {
        Verification::Exact(limits) => {
            if program != *source {
                source.compare_exact(&program, limits)?;
            }
            SemanticVerification::Exact
        }
        Verification::NotRequested => SemanticVerification::NotRequested,
    };
    Ok(TeleportationReport {
        non_clifford_before: non_clifford(source),
        non_clifford_after: non_clifford(&program),
        program,
        stop,
        semantics,
    })
}

#[cfg(test)]
#[path = "../../tests/unit/phase_teleportation.rs"]
mod tests;
