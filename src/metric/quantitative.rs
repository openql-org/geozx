// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! A bounded comparison model in the style of quantitative monoidal algebra: exact semantics
//! and numerical costs remain distinct.
use crate::rewrite::{
    self, CostRelation, RewriteMatch, RewriteReport, RuleId, StopReason, Verification,
};
use crate::{Error, EvaluationLimits, Graph, Result, WireCost, evaluate, wire_cost};

/// Numerical comparison settings, not a rigorous bound on floating-point error.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct NumericalPolicy {
    absolute: f64,
    relative: f64,
}
impl NumericalPolicy {
    pub fn new(absolute: f64, relative: f64) -> Result<Self> {
        if !absolute.is_finite() || !relative.is_finite() || absolute < 0.0 || relative < 0.0 {
            return Err(Error::InvalidTolerance);
        }
        Ok(Self { absolute, relative })
    }
    pub fn absolute(self) -> f64 {
        self.absolute
    }
    pub fn relative(self) -> f64 {
        self.relative
    }
}
impl Default for NumericalPolicy {
    fn default() -> Self {
        Self {
            absolute: 1e-12,
            relative: 1e-12,
        }
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NumericalOrdering {
    EstimatedDecrease,
    WithinTolerance,
    EstimatedIncrease,
}
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CostComparison {
    pub before: WireCost,
    pub after: WireCost,
    pub delta: f64,
    pub tolerance: f64,
    pub policy: NumericalPolicy,
    pub ordering: NumericalOrdering,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SemanticRelation {
    Equal,
    Different,
    Unknown(Error),
}
#[derive(Debug, Clone, PartialEq)]
pub enum DirectedDistance {
    /// Approximation to max(C(after)-C(before), 0), without tolerance-based clipping.
    FiniteEstimate(f64),
    /// Exact tensor comparison proved a difference, within the same interface type.
    Infinite,
    /// Evaluation did not establish equality or inequality.
    Unknown(Error),
}
#[derive(Debug, Clone, PartialEq)]
pub struct QuantitativeComparison {
    pub semantics: SemanticRelation,
    pub costs: CostComparison,
    pub distance: DirectedDistance,
}

fn same_interface(a: &Graph, b: &Graph) -> Result<bool> {
    if a.space().dimension() != b.space().dimension()
        || a.inputs().len() != b.inputs().len()
        || a.outputs().len() != b.outputs().len()
    {
        return Ok(false);
    }
    for (&left, &right) in a
        .inputs()
        .iter()
        .chain(a.outputs())
        .zip(b.inputs().iter().chain(b.outputs()))
    {
        let p = a.node(left)?.site;
        let q = b.node(right)?.site;
        if p != q || a.space().site(p)? != b.space().site(q)? {
            return Ok(false);
        }
    }
    Ok(true)
}
fn evaluation_unavailable(error: &Error) -> bool {
    matches!(
        error,
        Error::UnsupportedPhase | Error::EvaluationLimit(_) | Error::ArithmeticOverflow
    )
}
fn evaluation_relation(
    before: Result<crate::Matrix>,
    after: Result<crate::Matrix>,
) -> Result<SemanticRelation> {
    match (before, after) {
        (Ok(a), Ok(b)) => Ok(if a == b {
            SemanticRelation::Equal
        } else {
            SemanticRelation::Different
        }),
        (Err(e), other) | (other, Err(e)) => {
            if !evaluation_unavailable(&e) {
                return Err(e);
            }
            if let Err(other) = other
                && !evaluation_unavailable(&other)
            {
                return Err(other);
            }
            Ok(SemanticRelation::Unknown(e))
        }
    }
}
/// Exact tensor equality is independent of rewrite derivability and cost ordering.
/// Boundary types include ordered site IDs, their coordinates, and space dimension.
pub fn semantic_equal(
    before: &Graph,
    after: &Graph,
    limits: EvaluationLimits,
) -> Result<SemanticRelation> {
    before.validate()?;
    after.validate()?;
    if !same_interface(before, after)? {
        return Err(Error::BoundaryTypeMismatch);
    }
    evaluation_relation(evaluate(before, limits), evaluate(after, limits))
}
fn compare_estimates(
    before: WireCost,
    after: WireCost,
    policy: NumericalPolicy,
) -> Result<CostComparison> {
    let tolerance = policy.absolute + policy.relative * before.value.max(after.value);
    if !tolerance.is_finite() {
        return Err(Error::GeometryOverflow);
    }
    let delta = after.value - before.value;
    let ordering = if delta > tolerance {
        NumericalOrdering::EstimatedIncrease
    } else if delta < -tolerance {
        NumericalOrdering::EstimatedDecrease
    } else {
        NumericalOrdering::WithinTolerance
    };
    Ok(CostComparison {
        before,
        after,
        delta,
        tolerance,
        policy,
        ordering,
    })
}
/// Compare realization cost estimates without making a semantic equality claim.
pub fn compare_costs(
    before: &Graph,
    after: &Graph,
    policy: NumericalPolicy,
) -> Result<CostComparison> {
    compare_estimates(wire_cost(before)?, wire_cost(after)?, policy)
}
/// Compare diagrams of the same boundary type. Zero estimated distance is not a rewrite proof.
pub fn compare(
    before: &Graph,
    after: &Graph,
    limits: EvaluationLimits,
    policy: NumericalPolicy,
) -> Result<QuantitativeComparison> {
    let semantics = semantic_equal(before, after, limits)?;
    let costs = compare_costs(before, after, policy)?;
    let distance = match &semantics {
        SemanticRelation::Equal => DirectedDistance::FiniteEstimate(costs.delta.max(0.0)),
        SemanticRelation::Different => DirectedDistance::Infinite,
        SemanticRelation::Unknown(e) => DirectedDistance::Unknown(e.clone()),
    };
    Ok(QuantitativeComparison {
        semantics,
        costs,
        distance,
    })
}

#[derive(Debug, Clone, PartialEq)]
pub struct DirectedRewriteReport {
    pub rewrite: RewriteReport,
    /// Audited local proof, independent of the numerical ordering below.
    pub certificate: CostRelation,
    pub costs: CostComparison,
}
#[derive(Debug, Clone, PartialEq)]
pub struct DirectedSimplifyReport {
    pub steps: Vec<DirectedRewriteReport>,
    pub stop: StopReason,
}

/// Commit only a rule with exact tensor verification and an audited nonincrease certificate.
/// Numerical costs are trace estimates; a tolerance never authorizes a rewrite.
pub fn apply_nonincreasing(
    graph: &mut Graph,
    candidate: &RewriteMatch,
    limits: EvaluationLimits,
    policy: NumericalPolicy,
) -> Result<DirectedRewriteReport> {
    let before_cost = wire_cost(graph)?;
    let mut changed = graph.clone();
    let report = rewrite::apply(&mut changed, candidate, Verification::Exact(limits))?;
    let costs = compare_estimates(before_cost, wire_cost(&changed)?, policy)?;
    let result = DirectedRewriteReport {
        certificate: report.cost.relation.clone(),
        rewrite: report,
        costs,
    };
    *graph = changed;
    Ok(result)
}
/// A bounded atomic sequence; every committed step has exact semantics and a cost certificate.
pub fn simplify_nonincreasing(
    graph: &mut Graph,
    rules: &[RuleId],
    step_limit: usize,
    limits: EvaluationLimits,
    policy: NumericalPolicy,
) -> Result<DirectedSimplifyReport> {
    graph.validate()?;
    let mut changed = graph.clone();
    let mut steps = vec![];
    let stop = loop {
        let mut candidate = None;
        for &rule in rules {
            if let Some(found) = rewrite::find_matches(&changed, rule)?.into_iter().next() {
                candidate = Some(found);
                break;
            }
        }
        let Some(candidate) = candidate else {
            break StopReason::NoMatch;
        };
        if steps.len() == step_limit {
            break StopReason::StepLimit;
        }
        steps.push(apply_nonincreasing(
            &mut changed,
            &candidate,
            limits,
            policy,
        )?);
    };
    *graph = changed;
    Ok(DirectedSimplifyReport { steps, stop })
}

#[cfg(test)]
#[path = "../../tests/unit/quantitative.rs"]
mod tests;
