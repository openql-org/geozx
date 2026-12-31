// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! User rules propose graphs; the core owns validation, verification and commit.
use super::{SemanticVerification, StopReason, Verification, boundaries};
use crate::{Error, Graph, Result, graphlike::verify};
pub trait CustomRule {
    fn name(&self) -> &str;
    fn propose(&self, graph: &Graph) -> Result<Option<Graph>>;
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CustomRuleReport {
    pub rule: String,
    pub semantics: SemanticVerification,
    pub vertices_before: usize,
    pub vertices_after: usize,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CustomSimplifyReport {
    pub steps: Vec<CustomRuleReport>,
    pub stop: StopReason,
}
fn prepare(graph: &Graph, rule: &dyn CustomRule) -> Result<Option<Graph>> {
    graph.validate()?;
    let Some(changed) = rule.propose(graph)? else {
        return Ok(None);
    };
    changed.validate()?;
    if graph.space() != changed.space() || boundaries(graph)? != boundaries(&changed)? {
        return Err(Error::RewriteInvariantViolation);
    }
    Ok((changed != *graph).then_some(changed))
}
fn commit(
    graph: &mut Graph,
    changed: Graph,
    rule: &dyn CustomRule,
    verification: Verification,
) -> Result<CustomRuleReport> {
    let semantics = verify(graph, &changed, verification)?;
    let result = CustomRuleReport {
        rule: rule.name().to_owned(),
        semantics,
        vertices_before: graph.node_count(),
        vertices_after: changed.node_count(),
    };
    *graph = changed;
    Ok(result)
}
pub fn apply_custom(
    graph: &mut Graph,
    rule: &dyn CustomRule,
    verification: Verification,
) -> Result<Option<CustomRuleReport>> {
    let Some(changed) = prepare(graph, rule)? else {
        return Ok(None);
    };
    Ok(Some(commit(graph, changed, rule, verification)?))
}
pub fn simplify_custom(
    graph: &mut Graph,
    rules: &[&dyn CustomRule],
    max_steps: usize,
    verification: Verification,
) -> Result<CustomSimplifyReport> {
    graph.validate()?;
    let mut changed = graph.clone();
    let mut steps = vec![];
    let stop = loop {
        let mut found = None;
        for &rule in rules {
            if let Some(candidate) = prepare(&changed, rule)? {
                found = Some((rule, candidate));
                break;
            }
        }
        let Some((rule, candidate)) = found else {
            break StopReason::NoMatch;
        };
        if steps.len() == max_steps {
            break StopReason::StepLimit;
        }
        steps.push(commit(&mut changed, candidate, rule, verification)?);
    };
    *graph = changed;
    Ok(CustomSimplifyReport { steps, stop })
}
