// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Audited, transactional local rewrites. Matching alone never changes a graph.
use crate::graph::{Edge, Node};
use crate::{
    Cyclotomic8, EdgeId, EdgeKind, Error, EvaluationLimits, Graph, NodeId, NodeKind, RationalPhase,
    Result, SiteId, evaluate,
};
use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum RuleId {
    ZFusion,
    XFusion,
    Identity,
    HH,
    Hopf,
    Bialgebra,
    TransportDirect,
    TransportIdentity,
    Relocate,
}
impl RuleId {
    pub const ZX: [Self; 6] = [
        Self::ZFusion,
        Self::XFusion,
        Self::Identity,
        Self::HH,
        Self::Hopf,
        Self::Bialgebra,
    ];
    pub const GEOMETRIC: [Self; 3] = [
        Self::TransportDirect,
        Self::TransportIdentity,
        Self::Relocate,
    ];
    pub const ALL: [Self; 9] = [
        Self::ZFusion,
        Self::XFusion,
        Self::Identity,
        Self::HH,
        Self::Hopf,
        Self::Bialgebra,
        Self::TransportDirect,
        Self::TransportIdentity,
        Self::Relocate,
    ];
    fn targets_nodes(self) -> bool {
        matches!(
            self,
            Self::Identity | Self::TransportDirect | Self::Relocate
        )
    }
    pub fn as_str(self) -> &'static str {
        match self {
            Self::ZFusion => "ZX_Z_FUSION",
            Self::XFusion => "ZX_X_FUSION",
            Self::Identity => "ZX_IDENTITY",
            Self::HH => "ZX_HH",
            Self::Hopf => "ZX_HOPF",
            Self::Bialgebra => "ZX_BIALGEBRA",
            Self::TransportDirect => "GEO_TRANSPORT_DIRECT",
            Self::TransportIdentity => "GEO_TRANSPORT_ID",
            Self::Relocate => "GEO_RELOCATE",
        }
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Target {
    Edge(EdgeId),
    Node(NodeId),
    Relocate(NodeId, SiteId),
}

/// Opaque local match. The captured nodes and incidences are rechecked at application.
/// As with graph IDs, matches belong to the graph (or unchanged clone) they came from.
#[derive(Debug, Clone, PartialEq)]
pub struct RewriteMatch {
    rule: RuleId,
    target: Target,
    nodes: Vec<(NodeId, Node)>,
    edges: Vec<(EdgeId, Edge)>,
}
impl RewriteMatch {
    pub fn rule(&self) -> RuleId {
        self.rule
    }
    pub fn nodes(&self) -> impl Iterator<Item = NodeId> + '_ {
        self.nodes.iter().map(|(id, _)| *id)
    }
    pub fn edges(&self) -> impl Iterator<Item = EdgeId> + '_ {
        self.edges.iter().map(|(id, _)| *id)
    }
}

#[derive(Debug, Clone, Copy)]
pub enum Verification {
    /// Any unsupported phase, budget failure, or overflow aborts the rewrite.
    Exact(EvaluationLimits),
    /// Explicit opt-out for symbolic phases or large graphs; reported as unverified.
    NotRequested,
}
impl Default for Verification {
    fn default() -> Self {
        Self::Exact(EvaluationLimits::default())
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SemanticVerification {
    Exact,
    NotRequested,
}
/// Boundary lists with sites, which no rewrite may change.
#[derive(Debug, Clone, PartialEq, Eq)]
struct BoundarySnapshot {
    inputs: Vec<(NodeId, SiteId)>,
    outputs: Vec<(NodeId, SiteId)>,
}
/// A symbolic qubit transport cost term ||p-q||, separate from the f64 estimate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TransportTerm {
    pub edge: EdgeId,
    pub sites: [SiteId; 2],
}
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum CostRelation {
    UnchangedTerms,
    TriangleInequality {
        via: SiteId,
    },
    ZeroLengthRemoval,
    /// Bounds of the removed terms from below and of the added terms from above. All other
    /// terms are equal, so a decrease of these terms is the decrease of the complete cost.
    IntervalBound {
        before_lower_bits: u64,
        after_upper_bits: u64,
    },
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CostAudit {
    pub relation: CostRelation,
    /// Terms of the graph before the step that it does not have afterwards, by edge.
    pub removed: Vec<TransportTerm>,
    /// Terms of the graph after the step that it did not have before, by edge.
    pub added: Vec<TransportTerm>,
}
/// A committed rewrite, with all touched before IDs and added/removed IDs. Its size depends
/// on the matched place, not on the graph. The boundary with its sites never changes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RewriteReport {
    pub rule: RuleId,
    pub involved_nodes: Vec<NodeId>,
    pub involved_edges: Vec<EdgeId>,
    pub removed_nodes: Vec<NodeId>,
    pub removed_edges: Vec<EdgeId>,
    pub added_edges: Vec<EdgeId>,
    pub scalar_before: Cyclotomic8,
    pub scalar_after: Cyclotomic8,
    pub factor_before: crate::GlobalFactor,
    pub factor_after: crate::GlobalFactor,
    /// Exact symbolic certificate: equality or a local geometric inequality.
    pub cost: CostAudit,
    pub semantics: SemanticVerification,
    /// None for exact ZX rules and geometric proofs that do not use a numerical tolerance.
    pub numerical_tolerance: Option<String>,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum StopReason {
    NoMatch,
    StepLimit,
    WorkLimit,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimplifyReport {
    pub steps: Vec<RewriteReport>,
    pub stop: StopReason,
    pub work_consumed: usize,
}

fn snapshot(graph: &Graph, rule: RuleId, target: Target, ids: &[NodeId]) -> Result<RewriteMatch> {
    let mut nodes = vec![];
    for &id in ids {
        nodes.push((id, graph.node(id)?.clone()));
    }
    let edges = incident(graph, ids)?.into_iter();
    let edges = edges.map(|(id, edge)| (id, edge.clone())).collect();
    Ok(RewriteMatch {
        rule,
        target,
        nodes,
        edges,
    })
}
/// Edges at these nodes, once each, in ascending order.
fn incident<'a>(graph: &'a Graph, nodes: &[NodeId]) -> Result<Vec<(EdgeId, &'a Edge)>> {
    let mut ids = BTreeSet::new();
    for &node in nodes {
        ids.extend(graph.ports(node)?.iter().map(|p| p.edge));
    }
    ids.into_iter()
        .map(|id| Ok((id, graph.edge(id)?)))
        .collect()
}
fn local_edge(kind: EdgeKind) -> bool {
    matches!(kind, EdgeKind::Plain | EdgeKind::Hadamard)
}
/// Transport cost bounds of these edges if one node were at another site.
fn moved_bounds(
    graph: &Graph,
    edges: &[(EdgeId, &Edge)],
    moved: Option<(NodeId, SiteId)>,
) -> Result<crate::geometry::CostInterval> {
    let mut pairs = vec![];
    for (_, edge) in edges {
        let mut sites = [SiteId(0); 2];
        for (site, &end) in sites.iter_mut().zip(&edge.endpoints) {
            *site = match moved {
                Some((node, target)) if node == end => target,
                _ => graph.node(end)?.site,
            };
        }
        let touched = moved.is_some_and(|(node, _)| edge.endpoints.contains(&node));
        if touched && sites[0] != sites[1] || !touched && edge.kind == EdgeKind::Transport {
            pairs.push((sites[0], sites[1]));
        }
    }
    crate::geometry::bounds_for_sites(graph.space(), pairs)
}
/// Whether the cost of the edges at this node certainly decreases. All other transport terms
/// are the same.
fn relocation_helps(graph: &Graph, id: NodeId, site: SiteId) -> Result<bool> {
    let edges = incident(graph, &[id])?;
    let before = moved_bounds(graph, &edges, None);
    let after = moved_bounds(graph, &edges, Some((id, site)));
    Ok(matches!((before, after), (Ok(b), Ok(a)) if a.upper < b.lower))
}
fn match_target(graph: &Graph, rule: RuleId, target: Target) -> Result<Option<RewriteMatch>> {
    match (rule, target) {
        (RuleId::Hopf | RuleId::Bialgebra, Target::Edge(id)) => algebra::find(graph, rule, id),
        (RuleId::Relocate, Target::Relocate(id, site)) => {
            if graph.node(id)?.kind == NodeKind::Boundary || graph.node(id)?.site == site {
                return Ok(None);
            }
            let ports = graph.ports(id)?;
            if ports
                .iter()
                .any(|p| graph.edge(p.edge).unwrap().kind == EdgeKind::Hadamard)
            {
                return Ok(None);
            }
            if !relocation_helps(graph, id, site)? {
                return Ok(None);
            }
            let mut ids: BTreeSet<_> = ports
                .iter()
                .flat_map(|p| graph.edge(p.edge).unwrap().endpoints)
                .collect();
            ids.insert(id);
            Ok(Some(snapshot(
                graph,
                rule,
                target,
                &ids.into_iter().collect::<Vec<_>>(),
            )?))
        }
        (RuleId::TransportIdentity, Target::Edge(id)) => {
            let edge = graph.edge(id)?;
            if edge.kind != EdgeKind::Transport
                || graph.node(edge.endpoints[0])?.site != graph.node(edge.endpoints[1])?.site
            {
                return Ok(None);
            }
            Ok(Some(snapshot(graph, rule, target, &edge.endpoints)?))
        }
        (RuleId::TransportDirect, Target::Node(id)) => {
            let node = graph.node(id)?;
            let ports = graph.ports(id)?;
            if node.kind != NodeKind::Identity || ports.len() != 2 || ports[0].edge == ports[1].edge
            {
                return Ok(None);
            }
            for port in &ports {
                if graph.edge(port.edge)?.kind != EdgeKind::Transport {
                    return Ok(None);
                }
            }
            Ok(Some(snapshot(graph, rule, target, &[id])?))
        }
        (RuleId::Identity, Target::Node(id)) => {
            let n = graph.node(id)?;
            let identity = n.kind == NodeKind::Identity
                || (matches!(n.kind, NodeKind::ZSpider | NodeKind::XSpider)
                    && n.phase == Some(RationalPhase::ZERO));
            let ports = graph.ports(id)?;
            if !identity || ports.len() != 2 {
                return Ok(None);
            }
            for port in &ports {
                if !local_edge(graph.edge(port.edge)?.kind) {
                    return Ok(None);
                }
            }
            // A self-loop over a Hadamard edge has trace(H)=0, not trace(I)=2.
            if ports[0].edge == ports[1].edge && graph.edge(ports[0].edge)?.kind != EdgeKind::Plain
            {
                return Ok(None);
            }
            Ok(Some(snapshot(graph, rule, target, &[id])?))
        }
        (RuleId::ZFusion | RuleId::XFusion | RuleId::HH, Target::Edge(id)) => {
            let edge = graph.edge(id)?;
            let [a, b] = edge.endpoints;
            if a == b || edge.kind != EdgeKind::Plain {
                return Ok(None);
            }
            let na = graph.node(a)?;
            let nb = graph.node(b)?;
            let kind = match rule {
                RuleId::ZFusion => NodeKind::ZSpider,
                RuleId::XFusion => NodeKind::XSpider,
                _ => NodeKind::Hadamard,
            };
            if na.kind != kind || nb.kind != kind || na.site != nb.site {
                return Ok(None);
            }
            let mut connections = 0;
            for (_, e) in incident(graph, &[a, b])? {
                if e.endpoints == [a, b] || e.endpoints == [b, a] {
                    connections += 1;
                }
                if (e.endpoints == [a, a]) || (e.endpoints == [b, b]) {
                    return Ok(None);
                }
            }
            if connections != 1 {
                return Ok(None);
            }
            if rule == RuleId::HH {
                for v in [a, b] {
                    let ports = graph.ports(v)?;
                    if ports.len() != 2 {
                        return Ok(None);
                    }
                    for port in ports {
                        if !local_edge(graph.edge(port.edge)?.kind) {
                            return Ok(None);
                        }
                    }
                }
            }
            Ok(Some(snapshot(graph, rule, target, &[a, b])?))
        }
        _ => Ok(None),
    }
}
/// Enumerate candidates deterministically in ascending node/edge ID order.
/// This checks structural applicability; arithmetic and exact evaluation happen at apply.
pub fn find_matches(graph: &Graph, rule: RuleId) -> Result<Vec<RewriteMatch>> {
    graph.validate()?;
    let targets: Vec<_> = if rule == RuleId::Relocate {
        graph
            .nodes()
            .flat_map(|(id, _)| {
                graph
                    .space()
                    .sites()
                    .map(move |(site, _)| Target::Relocate(id, site))
            })
            .collect()
    } else if rule.targets_nodes() {
        graph.nodes().map(|(id, _)| Target::Node(id)).collect()
    } else {
        graph.edges().map(|(id, _)| Target::Edge(id)).collect()
    };
    let mut found = vec![];
    for target in targets {
        if let Some(m) = match_target(graph, rule, target)? {
            found.push(m);
        }
    }
    Ok(found)
}
/// Revalidate the local snapshot so callers cannot apply a stale match.
pub fn check_preconditions(graph: &Graph, candidate: &RewriteMatch) -> Result<()> {
    graph.validate()?;
    check_snapshot(
        candidate,
        match_target(graph, candidate.rule, candidate.target),
    )
}
/// Keep stale-candidate handling distinct from genuine matcher failures.
fn check_snapshot(candidate: &RewriteMatch, current: Result<Option<RewriteMatch>>) -> Result<()> {
    match current {
        Ok(Some(current)) if current == *candidate => Ok(()),
        Ok(_) | Err(Error::UnknownNode | Error::UnknownEdge) => Err(Error::StaleRewriteMatch),
        Err(e) => Err(e),
    }
}

fn boundaries(graph: &Graph) -> Result<BoundarySnapshot> {
    let list = |ids: &[NodeId]| {
        ids.iter()
            .map(|&id| Ok((id, graph.node(id)?.site)))
            .collect::<Result<Vec<_>>>()
    };
    Ok(BoundarySnapshot {
        inputs: list(graph.inputs())?,
        outputs: list(graph.outputs())?,
    })
}
fn transport_terms(graph: &Graph) -> Result<Vec<TransportTerm>> {
    graph
        .edges()
        .filter(|(_, e)| e.kind == EdgeKind::Transport)
        .map(|(id, e)| {
            Ok(TransportTerm {
                edge: id,
                sites: [
                    graph.node(e.endpoints[0])?.site,
                    graph.node(e.endpoints[1])?.site,
                ],
            })
        })
        .collect()
}
fn join_kind(a: EdgeKind, b: EdgeKind) -> Result<EdgeKind> {
    if !local_edge(a) || !local_edge(b) {
        return Err(Error::RewriteInvariantViolation);
    }
    Ok(if (a == EdgeKind::Hadamard) ^ (b == EdgeKind::Hadamard) {
        EdgeKind::Hadamard
    } else {
        EdgeKind::Plain
    })
}
fn outside(graph: &Graph, node: NodeId, excluded: Option<EdgeId>) -> Result<(NodeId, EdgeKind)> {
    let port = graph
        .ports(node)?
        .into_iter()
        .find(|p| Some(p.edge) != excluded)
        .ok_or(Error::RewriteInvariantViolation)?;
    let edge = graph.edge(port.edge)?;
    Ok((edge.endpoints[1 - port.end], edge.kind))
}
/// Replace a node with two different local edges by one edge.
fn join_identity(graph: &mut Graph, id: NodeId) -> Result<()> {
    let ports = graph.ports(id)?;
    let first = graph.edge(ports[0].edge)?;
    let a = first.endpoints[1 - ports[0].end];
    let ak = first.kind;
    let second = graph.edge(ports[1].edge)?;
    let b = second.endpoints[1 - ports[1].end];
    let kind = join_kind(ak, second.kind)?;
    graph.remove_node(id)?;
    graph.add_edge(a, b, kind)?;
    Ok(())
}
fn mutate(graph: &mut Graph, candidate: &RewriteMatch) -> Result<()> {
    match (candidate.rule, candidate.target) {
        (RuleId::Relocate, Target::Relocate(id, site)) => graph.move_node(id, site)?,
        (RuleId::Hopf | RuleId::Bialgebra, Target::Edge(_)) => algebra::apply(graph, candidate)?,

        (RuleId::TransportIdentity, Target::Edge(id)) => {
            graph.set_edge_kind(id, EdgeKind::Plain)?
        }
        (RuleId::TransportDirect, Target::Node(id)) => {
            let ports = graph.ports(id)?;
            let first = graph.edge(ports[0].edge)?.endpoints[1 - ports[0].end];
            let second = graph.edge(ports[1].edge)?.endpoints[1 - ports[1].end];
            graph.remove_node(id)?;
            graph.add_edge(first, second, EdgeKind::Transport)?;
        }

        (RuleId::ZFusion | RuleId::XFusion, Target::Edge(id)) => {
            let [keep, remove] = graph.edge(id)?.endpoints;
            let phase = graph
                .node(keep)?
                .phase
                .ok_or(Error::InvalidPhase)?
                .checked_add(graph.node(remove)?.phase.ok_or(Error::InvalidPhase)?)?;
            graph.set_phase(keep, phase)?;
            for port in graph.ports(remove)? {
                if port.edge != id {
                    graph.reconnect(port, keep)?;
                }
            }
            graph.remove_node(remove)?;
        }
        (RuleId::Identity, Target::Node(id)) => {
            let ports = graph.ports(id)?;
            if ports[0].edge == ports[1].edge {
                graph.multiply_scalar(Cyclotomic8::integer(2))?;
                graph.remove_node(id)?;
            } else {
                join_identity(graph, id)?;
            }
        }
        (RuleId::HH, Target::Edge(id)) => {
            let [a, b] = graph.edge(id)?.endpoints;
            let (left, ak) = outside(graph, a, Some(id))?;
            let (right, bk) = outside(graph, b, Some(id))?;
            let kind = join_kind(ak, bk)?;
            graph.remove_node(a)?;
            graph.remove_node(b)?;
            graph.add_edge(left, right, kind)?;
        }
        _ => return Err(Error::RewriteInvariantViolation),
    }
    Ok(())
}
/// The terms that only the first list has, and those that only the second list has.
fn term_changes(
    before: &[TransportTerm],
    after: &[TransportTerm],
) -> (Vec<TransportTerm>, Vec<TransportTerm>) {
    let key = |term: &TransportTerm| (term.edge, term.sites);
    let missing = |from: &[TransportTerm], other: &[TransportTerm]| -> Vec<TransportTerm> {
        let other: BTreeSet<_> = other.iter().map(key).collect();
        let kept = from.iter().filter(|term| !other.contains(&key(term)));
        kept.cloned().collect()
    };
    (missing(before, after), missing(after, before))
}
fn term_bounds(graph: &Graph, terms: &[TransportTerm]) -> Result<crate::geometry::CostInterval> {
    let pairs = terms.iter().map(|t| (t.sites[0], t.sites[1]));
    crate::geometry::bounds_for_sites(graph.space(), pairs)
}
/// Check the exact change of symbolic cost terms, never rounded f64 comparisons.
fn cost_compatible(
    relation: &CostRelation,
    removed: &[TransportTerm],
    added: &[TransportTerm],
) -> bool {
    match relation {
        CostRelation::ZeroLengthRemoval => {
            removed.len() == 1 && added.is_empty() && removed[0].sites[0] == removed[0].sites[1]
        }
        CostRelation::TriangleInequality { via } => {
            if removed.len() != 2 || added.len() != 1 {
                return false;
            }
            let endpoint = |term: &TransportTerm| {
                if term.sites[0] == *via {
                    Some(term.sites[1])
                } else if term.sites[1] == *via {
                    Some(term.sites[0])
                } else {
                    None
                }
            };
            match (endpoint(&removed[0]), endpoint(&removed[1])) {
                (Some(a), Some(b)) => added[0].sites == [a, b] || added[0].sites == [b, a],
                _ => false,
            }
        }
        CostRelation::UnchangedTerms => removed.is_empty() && added.is_empty(),
        CostRelation::IntervalBound {
            before_lower_bits,
            after_upper_bits,
        } => {
            let (a, b) = (
                f64::from_bits(*before_lower_bits),
                f64::from_bits(*after_upper_bits),
            );
            a.is_finite() && b.is_finite() && b >= 0. && b < a
        }
    }
}

/// The relation that a step has to satisfy, given the graph before it and its changed terms.
fn cost_relation(
    graph: &Graph,
    candidate: &RewriteMatch,
    (removed, added): (&[TransportTerm], &[TransportTerm]),
) -> Result<CostRelation> {
    Ok(match candidate.rule {
        RuleId::Relocate => CostRelation::IntervalBound {
            before_lower_bits: term_bounds(graph, removed)?.lower.to_bits(),
            after_upper_bits: term_bounds(graph, added)?.upper.to_bits(),
        },
        RuleId::TransportDirect => CostRelation::TriangleInequality {
            via: candidate.nodes[0].1.site,
        },
        RuleId::TransportIdentity => CostRelation::ZeroLengthRemoval,
        _ => CostRelation::UnchangedTerms,
    })
}
struct ChangeAudit {
    cost: CostAudit,
    semantics: SemanticVerification,
}
/// Independently test the commit gate against invalid proposed changes.
fn audit_change(
    relation: CostRelation,
    changed: &Graph,
    boundary_before: &BoundarySnapshot,
    cost_before: &[TransportTerm],
    matrix_before: Option<&crate::Matrix>,
    verification: Verification,
) -> Result<ChangeAudit> {
    changed.validate()?;
    let (removed, added) = term_changes(cost_before, &transport_terms(changed)?);
    if boundary_before != &boundaries(changed)? || !cost_compatible(&relation, &removed, &added) {
        return Err(Error::RewriteInvariantViolation);
    }
    if let CostRelation::IntervalBound {
        before_lower_bits,
        after_upper_bits,
    } = relation
    {
        let before = term_bounds(changed, &removed)?;
        let after = term_bounds(changed, &added)?;
        if before.lower.to_bits() != before_lower_bits || after.upper.to_bits() != after_upper_bits
        {
            return Err(Error::RewriteInvariantViolation);
        }
    }
    let semantics = match verification {
        Verification::Exact(limits) => {
            if Some(&evaluate(changed, limits)?) != matrix_before {
                return Err(Error::SemanticMismatch);
            }
            SemanticVerification::Exact
        }
        Verification::NotRequested => SemanticVerification::NotRequested,
    };
    Ok(ChangeAudit {
        cost: CostAudit {
            relation,
            removed,
            added,
        },
        semantics,
    })
}

/// Apply to a clone, validate invariants and (by default) exact semantics, then commit.
/// Every error leaves the original graph unchanged, including ID counters.
pub fn apply(
    graph: &mut Graph,
    candidate: &RewriteMatch,
    verification: Verification,
) -> Result<RewriteReport> {
    apply_change(graph, candidate, verification, mutate)
}

/// Transaction boundary shared by real rules and adversarial rule tests.
fn apply_change(
    graph: &mut Graph,
    candidate: &RewriteMatch,
    verification: Verification,
    change: fn(&mut Graph, &RewriteMatch) -> Result<()>,
) -> Result<RewriteReport> {
    check_preconditions(graph, candidate)?;
    let before_boundary = boundaries(graph)?;
    let before_cost = transport_terms(graph)?;
    let scalar_before = graph.scalar();
    let before_matrix = match verification {
        Verification::Exact(limits) => Some(evaluate(graph, limits)?),
        Verification::NotRequested => None,
    };
    let mut changed = graph.clone();
    change(&mut changed, candidate)?;
    let (removed, added) = term_changes(&before_cost, &transport_terms(&changed)?);
    let relation = cost_relation(graph, candidate, (&removed, &added))?;
    let audit = audit_change(
        relation,
        &changed,
        &before_boundary,
        &before_cost,
        before_matrix.as_ref(),
        verification,
    )?;
    let report = RewriteReport {
        rule: candidate.rule,
        involved_nodes: candidate.nodes().collect(),
        involved_edges: candidate.edges().collect(),
        removed_nodes: graph
            .nodes()
            .filter(|(id, _)| changed.node(*id).is_err())
            .map(|(id, _)| id)
            .collect(),
        removed_edges: graph
            .edges()
            .filter(|(id, _)| changed.edge(*id).is_err())
            .map(|(id, _)| id)
            .collect(),
        added_edges: changed
            .edges()
            .filter(|(id, _)| graph.edge(*id).is_err())
            .map(|(id, _)| id)
            .collect(),
        scalar_before,
        scalar_after: changed.scalar(),
        factor_before: graph.factor(),
        factor_after: changed.factor(),
        cost: audit.cost,
        semantics: audit.semantics,
        numerical_tolerance: None,
    };
    *graph = changed;
    Ok(report)
}

#[cfg(test)]
#[path = "../../tests/unit/rewrite.rs"]
mod tests;

#[path = "rewrite_algebra.rs"]
mod algebra;

pub mod axiom;
mod euler;
pub mod extension;
mod worklist;
pub use worklist::{RewriteLimits, simplify};
