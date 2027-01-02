// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Whole-diagram simplification, extraction, equivalence, and exact amplitudes.
use crate::{
    Cyclotomic8 as C, Error, EvaluationLimits, GlobalFactor, Graph, Result,
    diagram::DiagramLimits,
    graphlike::{GraphLike, verify},
    net::Net,
    phase::gcd,
    program::{Program, ProgramLimits},
    rewrite::{SemanticVerification, StopReason, Verification},
    stabilizer::{StabilizerLimits, equivalent_clifford_programs_up_to_global_phase},
};
use std::collections::BTreeMap;

pub use crate::net::Rule;

/// Which spiders a simplification may remove.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Level {
    /// Internal Clifford spiders.
    Interior,
    /// Also internal Pauli spiders next to a boundary spider with Pauli phase.
    Clifford,
    /// Also every remaining internal Pauli spider, by moving phases into gadgets,
    /// and gadgets with equal support.
    Full,
    /// Also third-order identities between all phases, which can lower the number of
    /// non-Clifford phases further. The result often has no circuit form, so extraction
    /// can return ExtractionStalled. The search is limited by `max_work`.
    ThirdOrder,
}
impl From<Level> for crate::net::Level {
    fn from(level: Level) -> Self {
        match level {
            Level::Interior => Self::Interior,
            Level::Clifford => Self::Clifford,
            Level::Full => Self::Full,
            Level::ThirdOrder => Self::ThirdOrder,
        }
    }
}
#[derive(Debug, Clone, Copy)]
pub struct SimplifyOptions {
    pub level: Level,
    pub max_steps: usize,
    /// Edge changes and spider visits.
    pub max_work: usize,
    pub verification: Verification,
}
impl Default for SimplifyOptions {
    fn default() -> Self {
        Self {
            level: Level::Full,
            max_steps: usize::MAX,
            max_work: 1_000_000_000,
            verification: Verification::Exact(EvaluationLimits::default()),
        }
    }
}
#[derive(Debug, Clone)]
pub struct SimplifyReport {
    /// Graph-like result with fresh node and edge identifiers and no layout.
    pub graph: GraphLike,
    pub rules: BTreeMap<Rule, usize>,
    pub stop: StopReason,
    /// Spiders whose phase is not a multiple of one half, before and after.
    pub non_clifford_before: usize,
    pub non_clifford_after: usize,
    pub work_consumed: usize,
    pub semantics: SemanticVerification,
}

/// Simplify an ordinary diagram on one site, retaining its complete scalar.
pub fn simplify(graph: &Graph, options: SimplifyOptions) -> Result<SimplifyReport> {
    let mut net = Net::new(graph, BTreeMap::new(), options.max_work)?;
    let phases = graph.nodes().filter_map(|(_, n)| n.phase);
    let non_clifford_before = phases.filter(|p| p.denominator() > 2).count();
    let stop = net.simplify(options.level.into(), options.max_steps)?;
    let result = net.to_graph_like(graph)?;
    Ok(SimplifyReport {
        semantics: verify(graph, result.graph(), options.verification)?,
        graph: result,
        rules: net.rules().clone(),
        stop,
        non_clifford_before,
        non_clifford_after: net.non_clifford(),
        work_consumed: options.max_work - net.work_left(),
    })
}

/// Extract an exact gate program from a diagram, including a fully simplified one.
/// Diagrams without a suitable flow return ExtractionStalled.
pub fn extract_program(
    graph: &Graph,
    limits: ProgramLimits,
    max_work: usize,
    verification: Verification,
) -> Result<Program> {
    let program = Net::new(graph, BTreeMap::new(), max_work)?.extract(limits)?;
    if let Verification::Exact(evaluation) = verification {
        let result = program.to_diagram(unbounded())?.to_factored_graph()?;
        verify(graph, &result, Verification::Exact(evaluation))?;
    }
    Ok(program)
}
/// Construction is already bounded by the gates of a validated program.
fn unbounded() -> DiagramLimits {
    DiagramLimits {
        max_vertices: usize::MAX,
    }
}
fn program_net(program: &Program, max_work: usize) -> Result<Net> {
    let graph = program.to_diagram(unbounded())?.to_factored_graph()?;
    Net::new(&graph, BTreeMap::new(), max_work)
}

/// Simplify a program as a diagram and extract a new program.
pub fn resynthesize(
    program: &Program,
    limits: ProgramLimits,
    options: SimplifyOptions,
) -> Result<Program> {
    let mut net = program_net(program, options.max_work)?;
    net.simplify(options.level.into(), options.max_steps)?;
    let result = net.extract(limits)?;
    if let Verification::Exact(evaluation) = options.verification {
        program.compare_exact(&result, evaluation)?;
    }
    Ok(result)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Equivalence {
    /// The programs are equal, including their global scalars.
    Equal,
    /// The first program is this nonzero multiple of the second.
    Proportional(C, GlobalFactor),
    /// No nonzero multiple of the second program equals the first.
    Different,
    /// The simplifier did not decide; this does not mean that they differ.
    Undecided,
}
/// Reduce the second program's adjoint after the first. If every remaining phase is
/// Clifford, the answer is exact; otherwise it is Undecided. This applies to widths far
/// beyond matrix evaluation. The second program must have a nonzero scalar of the form
/// sqrt(2)^k exp(i pi p); other scalars are Undecided.
pub fn check_equivalence(
    first: &Program,
    second: &Program,
    max_work: usize,
) -> Result<Equivalence> {
    if first.qubits() != second.qubits() {
        return Err(Error::BoundaryTypeMismatch);
    }
    let limits = ProgramLimits {
        max_qubits: usize::MAX,
        max_gates: usize::MAX,
    };
    // Second = u U with U unitary, so first = s u U follows from U^-1 first = s u.
    let bare = |p: &Program| Program::new(p.qubits(), p.gates().to_vec(), limits);
    let inverse = bare(second)?.adjoint(limits)?;
    let mut net = program_net(&inverse.compose(&bare(first)?, limits)?, max_work)?;
    net.simplify(crate::net::Level::Full, usize::MAX)?;
    if net.non_clifford() > 0 {
        net.simplify(crate::net::Level::ThirdOrder, usize::MAX)?;
    }
    if net.non_clifford() > 0 {
        return Ok(Equivalence::Undecided);
    }
    let remainder = bare(&net.clone().extract(limits)?)?;
    let tableau = StabilizerLimits {
        max_qubits: usize::MAX,
        max_work,
    };
    let identity = Program::new(first.qubits(), vec![], limits)?;
    if !equivalent_clifford_programs_up_to_global_phase(&remainder, &identity, tableau)? {
        return Ok(Equivalence::Different);
    }
    let (scalar, factor) = net.clifford_corner()?;
    let Some(second_factor) = as_factor(second.scalar()) else {
        return Ok(Equivalence::Undecided);
    };
    let divisor = second.factor().checked_mul(second_factor)?;
    let quotient = GlobalFactor {
        sqrt2_power: divisor
            .sqrt2_power
            .checked_neg()
            .ok_or(Error::ArithmeticOverflow)?,
        phase: divisor.phase.negated(),
    };
    let mut ratio = Program::new(0, vec![], limits)?;
    for (scalar, factor) in [
        (scalar, factor),
        (first.scalar(), first.factor()),
        (C::ONE, quotient),
    ] {
        ratio.multiply_scalar(scalar)?;
        ratio.multiply_factor(factor)?;
    }
    if ratio.scalar() == C::ZERO {
        return Ok(Equivalence::Undecided);
    }
    // Move the power of sqrt(2) and, if possible, the root of unity into the factor.
    let (odd, sqrt2_power) = ratio.scalar().split_sqrt_two();
    let power = GlobalFactor {
        sqrt2_power,
        phase: crate::RationalPhase::ZERO,
    };
    let (scalar, moved) = as_factor(ratio.scalar()).map_or((odd, power), |f| (C::ONE, f));
    let factor = ratio.factor().checked_mul(moved)?;
    if scalar == C::ONE && factor == GlobalFactor::ONE {
        Ok(Equivalence::Equal)
    } else {
        Ok(Equivalence::Proportional(scalar, factor))
    }
}
/// Write a coefficient as sqrt(2)^k times an eighth root of unity, if it is one.
fn as_factor(value: C) -> Option<GlobalFactor> {
    if value == C::ZERO {
        return None;
    }
    let (odd, sqrt2_power) = value.split_sqrt_two();
    let root = (0..8).find(|&k| odd == C::omega(k))?;
    let phase = crate::RationalPhase::new(i128::from(root), 4).ok()?;
    Some(GlobalFactor { sqrt2_power, phase })
}

#[derive(Debug, Clone, Copy)]
pub struct DecompositionLimits {
    /// Simplified diagrams in the sum.
    pub max_terms: usize,
    pub max_work: usize,
}
impl Default for DecompositionLimits {
    fn default() -> Self {
        Self {
            max_terms: 1 << 20,
            max_work: 1_000_000_000,
        }
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DecompositionReport {
    pub value: C,
    pub terms: usize,
}
fn decompose(net: Net, limits: DecompositionLimits) -> Result<DecompositionReport> {
    let mut left = limits.max_terms;
    let value = net.value(&mut left)?;
    Ok(DecompositionReport {
        value,
        terms: limits.max_terms - left,
    })
}
/// Exact value of a graph without boundaries. The number of terms is exponential in
/// half the number of non-Clifford phases that remain, not in the diagram's width.
pub fn evaluate_closed(graph: &Graph, limits: DecompositionLimits) -> Result<DecompositionReport> {
    decompose(Net::new(graph, BTreeMap::new(), limits.max_work)?, limits)
}
/// Exact matrix entry <output| program |input>, with qubit 0 first in both.
pub fn amplitude(
    program: &Program,
    input: &[bool],
    output: &[bool],
    limits: DecompositionLimits,
) -> Result<DecompositionReport> {
    if input.len() != program.qubits() || output.len() != program.qubits() {
        return Err(Error::BoundaryTypeMismatch);
    }
    let mut net = program_net(program, limits.max_work)?;
    net.plug(&[input, output].concat())?;
    decompose(net, limits)
}

/// The relation of two diagrams as linear maps.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiagramEquivalence {
    /// The maps are equal, including their scalars.
    Equal,
    /// The first map is numerator * factor / denominator times the second, and both are
    /// nonzero. The denominator is odd and positive, in lowest terms with the numerator.
    Proportional {
        numerator: C,
        denominator: i128,
        factor: GlobalFactor,
    },
    /// No nonzero multiple of the second map equals the first.
    Different,
    /// Phases that are not multiples of pi/4 remain. This does not mean that the maps differ.
    Undecided,
}
/// Compare two diagrams on one site with the same numbers of inputs and outputs. They need not
/// be unitary, so qubits can start or end within them.
///
/// With <X, Y> = tr(X^dagger Y), the Cauchy-Schwarz inequality is an equality exactly if the maps
/// are proportional, and then A = (<B, A> / <B, B>) B. The traces are values of closed diagrams.
/// The limits apply to each of the three, and an exceeded limit is an error.
pub fn check_diagram_equivalence(
    first: &Graph,
    second: &Graph,
    limits: DecompositionLimits,
) -> Result<DiagramEquivalence> {
    let shape = |g: &Graph| (g.inputs().len(), g.outputs().len());
    if shape(first) != shape(second) {
        return Err(Error::BoundaryTypeMismatch);
    }
    match compare_traces(first, second, limits) {
        Err(Error::UnsupportedPhase) => Ok(DiagramEquivalence::Undecided),
        result => result,
    }
}
fn inverse(factor: GlobalFactor) -> Result<GlobalFactor> {
    let power = factor.sqrt2_power.checked_neg();
    Ok(GlobalFactor {
        sqrt2_power: power.ok_or(Error::ArithmeticOverflow)?,
        phase: factor.phase.negated(),
    })
}
/// A nonzero product as a number that sqrt(2) does not divide and the power of sqrt(2).
fn product(a: (C, i128), b: (C, i128)) -> Result<(C, i128)> {
    let (odd, power) = a.0.checked_mul(b.0)?.split_sqrt_two();
    Ok((odd, a.1 + b.1 + power))
}
fn compare_traces(
    first: &Graph,
    second: &Graph,
    limits: DecompositionLimits,
) -> Result<DiagramEquivalence> {
    // Phases of the factors need not be multiples of pi/4, so they stay outside the traces.
    let bare = |graph: &Graph| -> Result<Graph> {
        let mut graph = graph.clone();
        graph.multiply_factor(inverse(graph.factor())?)?;
        Ok(graph)
    };
    let (a, b) = (bare(first)?, bare(second)?);
    // One common positive factor keeps the traces of isometries on many qubits small.
    let wires = (first.inputs().len() + first.outputs().len()) as i128;
    let trace = |x: &Graph, y: &Graph| -> Result<C> {
        let mut closed = x.adjoint()?.compose(y)?.trace()?;
        closed.multiply_factor(GlobalFactor {
            sqrt2_power: -wires,
            phase: crate::RationalPhase::ZERO,
        })?;
        Ok(evaluate_closed(&closed, limits)?.value)
    };
    let (aa, bb) = (trace(&a, &a)?, trace(&b, &b)?);
    match [aa, bb].map(|x| x == C::ZERO) {
        [true, true] => return Ok(DiagramEquivalence::Equal),
        [false, false] => {}
        _ => return Ok(DiagramEquivalence::Different),
    }
    let ba = trace(&b, &a)?;
    if ba == C::ZERO {
        return Ok(DiagramEquivalence::Different);
    }
    let split = C::split_sqrt_two;
    let square = product(split(ba), split(ba.conjugate()?))?;
    if square != product(split(aa), split(bb))? {
        return Ok(DiagramEquivalence::Different);
    }
    // <B, B> is sqrt(2)^q (x + y sqrt(2)) with x odd. Its product with x - y sqrt(2) is the odd
    // integer x^2 - 2 y^2, which is negative if this conjugation changes the sign of sqrt(2)^q.
    let ((numerator, p), (odd, q)) = (split(ba), split(bb));
    let [x, y, _, _] = odd.coefficients();
    let other = C::new([x, -y, 0, y], 0);
    let norm = odd.checked_mul(other)?.coefficients()[0];
    let numerator = numerator.checked_mul(other)?.coefficients();
    let common = numerator.iter().map(|c| c.unsigned_abs());
    let divisor = common.fold(norm.unsigned_abs(), gcd) as i128 * norm.signum();
    let (numerator, denominator) = (C::new(numerator.map(|c| c / divisor), 0), norm / divisor);
    let ratio = GlobalFactor {
        sqrt2_power: p - q,
        phase: crate::RationalPhase::ZERO,
    };
    let mut factor = first.factor().checked_mul(inverse(second.factor())?)?;
    factor = factor.checked_mul(ratio)?;
    let root = as_factor(numerator).filter(|_| denominator == 1);
    if let Some(root) = root {
        factor = factor.checked_mul(root)?;
    }
    let numerator = if root.is_some() { C::ONE } else { numerator };
    if root.is_some() && factor == GlobalFactor::ONE {
        return Ok(DiagramEquivalence::Equal);
    }
    Ok(DiagramEquivalence::Proportional {
        numerator,
        denominator,
        factor,
    })
}
