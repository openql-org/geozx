// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Bounded simplification that looks again only at targets near the last change.
use super::{
    BoundarySnapshot, CostAudit, RewriteMatch, RewriteReport, RuleId, SemanticVerification,
    SimplifyReport, StopReason, Target, TransportTerm, Verification, boundaries, cost_compatible,
    cost_relation, match_target, mutate, term_changes, transport_terms,
};
use crate::{EdgeId, EdgeKind, Error, Graph, Matrix, NodeId, Result, evaluate};
use std::collections::{BTreeMap, BTreeSet};

/// Budgets of `simplify`. A plain number is a step limit with the default work.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RewriteLimits {
    pub max_steps: usize,
    /// Incidences visited by matching and by the steps.
    pub max_work: usize,
}
impl Default for RewriteLimits {
    fn default() -> Self {
        Self {
            max_steps: 100_000,
            max_work: 100_000_000,
        }
    }
}
impl From<usize> for RewriteLimits {
    fn from(max_steps: usize) -> Self {
        Self {
            max_steps,
            ..Self::default()
        }
    }
}

enum Search {
    Found(RewriteMatch),
    Nothing,
    OutOfWork,
}
/// Targets of one rule that can match. Every other target had no match when it was last
/// examined, and nothing that its match depends on has changed since.
struct Queue {
    rule: RuleId,
    nodes: BTreeSet<NodeId>,
    edges: BTreeSet<EdgeId>,
}
impl Queue {
    fn new(rule: RuleId, graph: &Graph) -> Self {
        let mut queue = Self {
            rule,
            nodes: BTreeSet::new(),
            edges: BTreeSet::new(),
        };
        if rule.targets_nodes() {
            queue.nodes = graph.nodes().map(|(id, _)| id).collect();
        } else {
            queue.edges = graph.edges().map(|(id, _)| id).collect();
        }
        queue
    }
    /// The match with the smallest target.
    fn first(&mut self, graph: &Graph, work: &mut usize) -> Result<Search> {
        while let Some(&id) = self.nodes.first() {
            // Removed nodes have no match.
            if graph.node(id).is_ok() {
                let targets: Vec<_> = if self.rule == RuleId::Relocate {
                    let sites = graph.space().sites();
                    sites.map(|(site, _)| Target::Relocate(id, site)).collect()
                } else {
                    vec![Target::Node(id)]
                };
                for target in targets {
                    if !charge(work, 1 + graph.degree(id)) {
                        return Ok(Search::OutOfWork);
                    }
                    if let Some(found) = match_target(graph, self.rule, target)? {
                        return Ok(Search::Found(found));
                    }
                }
            }
            self.nodes.pop_first();
        }
        while let Some(&id) = self.edges.first() {
            if let Ok(edge) = graph.edge(id) {
                let [a, b] = edge.endpoints;
                if !charge(work, 1 + graph.degree(a) + graph.degree(b)) {
                    return Ok(Search::OutOfWork);
                }
                if let Some(found) = match_target(graph, self.rule, Target::Edge(id))? {
                    return Ok(Search::Found(found));
                }
            }
            self.edges.pop_first();
        }
        Ok(Search::Nothing)
    }
    /// Examine again what depends on nodes whose own data or incidences have changed.
    fn wake(&mut self, graph: &Graph, touched: &BTreeSet<NodeId>, work: &mut usize) -> Result<()> {
        if self.rule.targets_nodes() {
            charge(work, touched.len());
            self.nodes.extend(touched);
            return Ok(());
        }
        for &node in touched {
            let ports = graph.ports(node)?;
            charge(work, ports.len());
            self.edges.extend(ports.iter().map(|p| p.edge));
            // The square of a bialgebra reaches one step further, through spiders with
            // three legs only.
            if self.rule != RuleId::Bialgebra || ports.len() != 3 {
                continue;
            }
            for port in ports {
                let next = graph.edge(port.edge)?.endpoints[1 - port.end];
                if graph.degree(next) == 3 {
                    self.edges.extend(graph.ports(next)?.iter().map(|p| p.edge));
                }
            }
        }
        Ok(())
    }
}
/// Nothing is left after a cost that the budget does not cover.
fn charge(work: &mut usize, cost: usize) -> bool {
    let covered = cost <= *work;
    *work = work.saturating_sub(cost);
    covered
}

/// State carried from step to step, so that a step costs only its neighborhood.
struct Run {
    graph: Graph,
    queues: Vec<Queue>,
    boundary: BoundarySnapshot,
    /// Transport terms of the current graph.
    terms: BTreeMap<EdgeId, TransportTerm>,
    /// The matrix that every step has to keep; evaluated for the first step.
    matrix: Option<Matrix>,
    work: usize,
}
impl Run {
    fn new(graph: &Graph, rules: &[RuleId], work: usize) -> Result<Self> {
        graph.validate()?;
        Ok(Self {
            graph: graph.clone(),
            queues: rules.iter().map(|&rule| Queue::new(rule, graph)).collect(),
            boundary: boundaries(graph)?,
            terms: transport_terms(graph)?
                .into_iter()
                .map(|t| (t.edge, t))
                .collect(),
            matrix: None,
            work,
        })
    }
    /// The result, if the complete graph agrees with the state that the steps recorded.
    fn finish(self) -> Result<Graph> {
        self.graph.validate()?;
        let terms = transport_terms(&self.graph)?;
        if boundaries(&self.graph)? != self.boundary || !terms.iter().eq(self.terms.values()) {
            return Err(Error::RewriteInvariantViolation);
        }
        Ok(self.graph)
    }
    fn first(&mut self) -> Result<Search> {
        for queue in &mut self.queues {
            match queue.first(&self.graph, &mut self.work)? {
                Search::Nothing => {}
                other => return Ok(other),
            }
        }
        Ok(Search::Nothing)
    }
    fn step(
        &mut self,
        found: &RewriteMatch,
        verification: Verification,
        change: fn(&mut Graph, &RewriteMatch) -> Result<()>,
    ) -> Result<RewriteReport> {
        if let (Verification::Exact(limits), None) = (verification, &self.matrix) {
            self.matrix = Some(evaluate(&self.graph, limits)?);
        }
        let (scalar_before, factor_before) = (self.graph.scalar(), self.graph.factor());
        let (_, next_edge) = self.graph.allocation_cursor();
        change(&mut self.graph, found)?;
        let graph = &self.graph;
        // A rule changes only the matched nodes, their edges, and edges that it adds.
        let old: Vec<_> = found.edges().collect();
        let added: Vec<_> = graph.edges_from(next_edge).map(|(id, _)| id).collect();
        let mut removed_nodes: Vec<_> = found.nodes().collect();
        removed_nodes.retain(|&id| graph.node(id).is_err());
        removed_nodes.sort();
        let mut removed_edges = old.clone();
        removed_edges.retain(|&id| graph.edge(id).is_err());

        let before = old.iter().filter_map(|id| self.terms.remove(id));
        let before: Vec<_> = before.collect();
        let mut after = vec![];
        // Every edge that a rule removes has only matched ends or is replaced by an added
        // or rewired edge at the same outer node.
        let mut touched: BTreeSet<_> = found.nodes().collect();
        for &id in old.iter().chain(&added) {
            if let Ok(edge) = graph.edge(id) {
                touched.extend(edge.endpoints);
                if edge.kind == EdgeKind::Transport {
                    let [a, b] = edge.endpoints;
                    let sites = [graph.node(a)?.site, graph.node(b)?.site];
                    after.push(TransportTerm { edge: id, sites });
                }
            }
        }
        touched.retain(|&id| graph.node(id).is_ok());
        // No other term can change, so the lists of these edges have the complete change.
        let (removed, added_terms) = term_changes(&before, &after);
        let relation = cost_relation(graph, found, (&removed, &added_terms))?;
        if !cost_compatible(&relation, &removed, &added_terms) {
            return Err(Error::RewriteInvariantViolation);
        }
        self.terms.extend(after.into_iter().map(|t| (t.edge, t)));
        let semantics = match verification {
            Verification::Exact(limits) => {
                if Some(evaluate(graph, limits)?) != self.matrix {
                    return Err(Error::SemanticMismatch);
                }
                SemanticVerification::Exact
            }
            Verification::NotRequested => SemanticVerification::NotRequested,
        };
        for queue in &mut self.queues {
            queue.wake(graph, &touched, &mut self.work)?;
        }
        Ok(RewriteReport {
            rule: found.rule,
            involved_nodes: found.nodes().collect(),
            involved_edges: old,
            removed_nodes,
            removed_edges,
            added_edges: added,
            scalar_before,
            scalar_after: self.graph.scalar(),
            factor_before,
            factor_after: self.graph.factor(),
            cost: CostAudit {
                relation,
                removed,
                added: added_terms,
            },
            semantics,
            numerical_tolerance: None,
        })
    }
}

/// Deterministic bounded simplification, using caller's rule order then ascending IDs.
/// The whole call is transactional: any failure rolls back all steps in this call.
/// A step or work limit is a normal stop with a trace, and the graph after these steps is
/// kept; it never silently claims a normal form. Each step has the report of `apply`;
/// the complete graph, boundary, and transport terms are checked before the commit.
pub fn simplify(
    graph: &mut Graph,
    rules: &[RuleId],
    limits: impl Into<RewriteLimits>,
    verification: Verification,
) -> Result<SimplifyReport> {
    simplify_within(graph, rules, limits.into(), verification)
}
fn simplify_within(
    graph: &mut Graph,
    rules: &[RuleId],
    limits: RewriteLimits,
    verification: Verification,
) -> Result<SimplifyReport> {
    let mut run = Run::new(graph, rules, limits.max_work)?;
    let mut steps = vec![];
    let stop = loop {
        let found = match run.first()? {
            Search::Found(found) => found,
            Search::Nothing => break StopReason::NoMatch,
            Search::OutOfWork => break StopReason::WorkLimit,
        };
        if steps.len() == limits.max_steps {
            break StopReason::StepLimit;
        }
        // Bounds the size of the report up to a constant factor.
        if !charge(&mut run.work, 1 + found.nodes.len() + found.edges.len()) {
            break StopReason::WorkLimit;
        }
        steps.push(run.step(&found, verification, mutate)?);
    };
    let work_consumed = limits.max_work - run.work;
    *graph = run.finish()?;
    Ok(SimplifyReport {
        steps,
        stop,
        work_consumed,
    })
}

#[cfg(test)]
#[path = "../../../tests/unit/worklist.rs"]
mod tests;
