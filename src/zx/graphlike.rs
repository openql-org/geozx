// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Scalar-aware graph-like normalization and internal Clifford elimination.
use crate::error::within;
use crate::{
    Cyclotomic8 as C, EdgeKind as E, Error, GlobalFactor, Graph, NodeId, NodeKind as N,
    RationalPhase as P, Result, evaluate,
    rewrite::{SemanticVerification, StopReason, Verification},
};
use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy)]
pub struct GraphLikeLimits {
    pub max_vertices: usize,
    pub max_edges: usize,
    pub max_steps: usize,
}
impl Default for GraphLikeLimits {
    fn default() -> Self {
        Self {
            max_vertices: 256,
            max_edges: 4096,
            max_steps: 10000,
        }
    }
}

/// All spiders are Z, internal edges are simple Hadamard edges, and each
/// boundary has its own spider through a Plain edge. All nodes share one site.
#[derive(Debug, Clone, PartialEq)]
pub struct GraphLike {
    graph: Graph,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GraphLikeReport {
    pub removed: Vec<NodeId>,
    pub scalar_before: C,
    pub scalar_after: C,
    pub factor_before: GlobalFactor,
    pub factor_after: GlobalFactor,
    pub semantics: SemanticVerification,
}

/// A bounded trace distinguishes exhaustion of supported rules from a step cap.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GraphLikeReductionReport {
    pub steps: Vec<GraphLikeReport>,
    pub stop: StopReason,
}

pub(crate) fn verify(
    before: &Graph,
    after: &Graph,
    verification: Verification,
) -> Result<SemanticVerification> {
    match verification {
        Verification::Exact(limits) => {
            if evaluate(before, limits)? != evaluate(after, limits)? {
                return Err(Error::SemanticMismatch);
            }
            Ok(SemanticVerification::Exact)
        }
        Verification::NotRequested => Ok(SemanticVerification::NotRequested),
    }
}
fn local(graph: &Graph) -> Result<()> {
    graph.validate()?;
    let site = graph.nodes().next().map(|(_, n)| n.site);
    if graph.nodes().any(|(_, n)| Some(n.site) != site)
        || graph.edges().any(|(_, e)| e.kind == E::Transport)
    {
        return Err(Error::ExpectedOrdinaryZx);
    }
    Ok(())
}
fn check_size(graph: &Graph, limits: GraphLikeLimits) -> Result<()> {
    for (amount, limit, name) in [
        (graph.node_count(), limits.max_vertices, "max_vertices"),
        (graph.edge_count(), limits.max_edges, "max_edges"),
    ] {
        within(Some(amount), limit, name, Error::GraphLikeLimit)?;
    }
    Ok(())
}
fn other(graph: &Graph, port: crate::Port) -> Result<NodeId> {
    let e = graph.edge(port.edge)?;
    Ok(e.endpoints[1 - port.end])
}
fn toggle_kind(kind: E) -> E {
    if kind == E::Plain {
        E::Hadamard
    } else {
        E::Plain
    }
}
fn add_phase(graph: &mut Graph, node: NodeId, phase: P) -> Result<()> {
    let old = graph.node(node)?.phase.ok_or(Error::InvalidPhase)?;
    graph.set_phase(node, old.checked_add(phase)?)
}
/// Multiply by sqrt(2)^power using checked exact arithmetic.
pub(crate) fn scale_sqrt(graph: &mut Graph, power: i128) -> Result<()> {
    graph.multiply_factor(GlobalFactor {
        sqrt2_power: power,
        phase: P::ZERO,
    })
}

impl GraphLike {
    /// Check an already normalized graph without changing it.
    pub fn new(graph: Graph) -> Result<Self> {
        local(&graph)?;
        let mut pairs = BTreeSet::new();
        let mut attached = BTreeSet::new();
        for (_, node) in graph.nodes() {
            if !matches!(node.kind, N::ZSpider | N::Boundary) {
                return Err(Error::NotGraphLike);
            }
        }
        for (_, edge) in graph.edges() {
            let [a, b] = edge.endpoints;
            let boundary = graph.node(a)?.kind == N::Boundary || graph.node(b)?.kind == N::Boundary;
            if boundary {
                let spider = if graph.node(a)?.kind == N::Boundary {
                    b
                } else {
                    a
                };
                if graph.node(spider)?.kind != N::ZSpider
                    || edge.kind != E::Plain
                    || !attached.insert(spider)
                {
                    return Err(Error::NotGraphLike);
                }
            } else if a == b
                || edge.kind != E::Hadamard
                || !pairs.insert(if a < b { (a, b) } else { (b, a) })
            {
                return Err(Error::NotGraphLike);
            }
        }
        Ok(Self { graph })
    }
    pub fn graph(&self) -> &Graph {
        &self.graph
    }
    pub fn into_graph(self) -> Graph {
        self.graph
    }
    fn internal_neighbors(&self, node: NodeId) -> Result<Vec<NodeId>> {
        if self.graph.node(node)?.kind != N::ZSpider {
            return Err(Error::InvalidGraphRewrite);
        }
        let mut neighbors = vec![];
        for port in self.graph.ports(node)? {
            let neighbor = other(&self.graph, port)?;
            if self.graph.node(neighbor)?.kind == N::Boundary {
                return Err(Error::InvalidGraphRewrite);
            }
            neighbors.push(neighbor);
        }
        Ok(neighbors)
    }
    fn commit(&mut self, changed: Graph, verification: Verification) -> Result<GraphLikeReport> {
        let checked = Self::new(changed)?;
        let report = GraphLikeReport {
            removed: self
                .graph
                .nodes()
                .filter(|(id, _)| checked.graph.node(*id).is_err())
                .map(|(id, _)| id)
                .collect(),
            scalar_before: self.graph.scalar(),
            scalar_after: checked.graph.scalar(),
            factor_before: self.graph.factor(),
            factor_after: checked.graph.factor(),
            semantics: verify(&self.graph, &checked.graph, verification)?,
        };
        *self = checked;
        Ok(report)
    }
    /// Remove an internal +/- pi/2 spider by complementing its neighborhood.
    pub fn local_complement(
        &mut self,
        node: NodeId,
        verification: Verification,
    ) -> Result<GraphLikeReport> {
        let neighbors = self.internal_neighbors(node)?;
        let phase = self.graph.node(node)?.phase.ok_or(Error::InvalidPhase)?;
        if phase != P::new(1, 2)? && phase != P::new(3, 2)? {
            return Err(Error::InvalidGraphRewrite);
        }
        let mut changed = self.graph.clone();
        let before = changed.edges().count();
        changed.remove_node(node)?;
        for (i, &a) in neighbors.iter().enumerate() {
            add_phase(&mut changed, a, phase.negated())?;
            for &b in &neighbors[i + 1..] {
                toggle_edge(&mut changed, a, b)?;
            }
        }
        let delta = changed.edges().count() as i128 - before as i128;
        changed.multiply_factor(GlobalFactor {
            sqrt2_power: delta + 1,
            phase: if phase == P::new(1, 2)? {
                P::new(1, 4)?
            } else {
                P::new(7, 4)?
            },
        })?;
        self.commit(changed, verification)
    }
    /// Remove two adjacent internal Pauli spiders, retaining all scalar factors.
    pub fn pivot(
        &mut self,
        u: NodeId,
        v: NodeId,
        verification: Verification,
    ) -> Result<GraphLikeReport> {
        let a = self.internal_neighbors(u)?;
        let b = self.internal_neighbors(v)?;
        let pa = self.graph.node(u)?.phase.ok_or(Error::InvalidPhase)?;
        let pb = self.graph.node(v)?.phase.ok_or(Error::InvalidPhase)?;
        let pi = P::new(1, 1)?;
        if !a.contains(&v) || ![P::ZERO, pi].contains(&pa) || ![P::ZERO, pi].contains(&pb) {
            return Err(Error::InvalidGraphRewrite);
        }
        let a: Vec<_> = a.into_iter().filter(|&n| n != v).collect();
        let b: Vec<_> = b.into_iter().filter(|&n| n != u).collect();
        let mut changed = self.graph.clone();
        let before = changed.edges().count();
        changed.remove_node(u)?;
        changed.remove_node(v)?;
        for &i in &a {
            add_phase(&mut changed, i, pb)?;
            for &j in &b {
                if i == j {
                    add_phase(&mut changed, i, pi)?;
                } else {
                    toggle_edge(&mut changed, i, j)?;
                }
            }
        }
        for &j in &b {
            add_phase(&mut changed, j, pa)?;
        }
        let sign = if pa == pi && pb == pi { -2 } else { 2 };
        let delta = changed.edges().count() as i128 - before as i128;
        changed.multiply_factor(GlobalFactor {
            sqrt2_power: delta + 2,
            phase: if sign < 0 { pi } else { P::ZERO },
        })?;
        self.commit(changed, verification)
    }
    /// Deterministic internal Clifford elimination; boundary-adjacent nodes stay.
    /// Atomic on error; reports whether supported matches are exhausted or capped.
    pub fn reduce(
        &mut self,
        max_steps: usize,
        verification: Verification,
    ) -> Result<GraphLikeReductionReport> {
        let mut changed = self.clone();
        let mut steps = vec![];
        let stop = loop {
            // Plain edges are exactly boundary attachments in graph-like form.
            let blocked: BTreeSet<_> = changed
                .graph
                .edges()
                .filter(|(_, edge)| edge.kind == E::Plain)
                .flat_map(|(_, edge)| edge.endpoints)
                .collect();
            let nodes: Vec<_> = changed
                .graph
                .nodes()
                .filter(|(id, node)| node.kind == N::ZSpider && !blocked.contains(id))
                .map(|(id, node)| (id, node.phase.unwrap()))
                .collect();
            let half = nodes
                .iter()
                .find(|(_, phase)| phase.denominator() == 2)
                .map(|&(id, _)| id);
            let pauli: BTreeSet<_> = nodes
                .iter()
                .filter(|(_, phase)| phase.denominator() == 1)
                .map(|&(id, _)| id)
                .collect();
            let pair = changed
                .graph
                .edges()
                .filter_map(|(_, edge)| {
                    let [a, b] = edge.endpoints;
                    (pauli.contains(&a) && pauli.contains(&b)).then_some(if a < b {
                        (a, b)
                    } else {
                        (b, a)
                    })
                })
                .min();
            let candidate = half
                .map(|node| (node, None))
                .or_else(|| pair.map(|(u, v)| (u, Some(v))));
            let Some((u, pivot)) = candidate else {
                break StopReason::NoMatch;
            };
            if steps.len() == max_steps {
                break StopReason::StepLimit;
            }
            steps.push(match pivot {
                Some(v) => changed.pivot(u, v, verification)?,
                None => changed.local_complement(u, verification)?,
            });
        };
        *self = changed;
        Ok(GraphLikeReductionReport { steps, stop })
    }
}
fn toggle_edge(graph: &mut Graph, a: NodeId, b: NodeId) -> Result<()> {
    let edge = graph
        .edges()
        .find(|(_, e)| e.endpoints == [a, b] || e.endpoints == [b, a])
        .map(|(id, _)| id);
    if let Some(edge) = edge {
        graph.remove_edge(edge)?;
    } else {
        graph.add_edge(a, b, E::Hadamard)?;
    }
    Ok(())
}

/// Normalize independently of circuit provenance; no geometry is silently forgotten.
pub fn normalize(
    graph: &Graph,
    limits: GraphLikeLimits,
    verification: Verification,
) -> Result<GraphLike> {
    local(graph)?;
    check_size(graph, limits)?;
    let mut g = graph.clone();
    let mut steps = 0;
    loop {
        check_size(&g, limits)?;
        let action = normalization_step(&g)?;
        let Some(action) = action else {
            break;
        };
        if steps == limits.max_steps {
            return Err(Error::GraphLikeLimit(Some("max_steps")));
        }
        action.apply(&mut g)?;
        steps += 1;
    }
    check_size(&g, limits)?;
    let result = GraphLike::new(g)?;
    verify(graph, result.graph(), verification)?;
    Ok(result)
}

enum Normalization {
    Color(NodeId),
    Box(NodeId),
    Fuse(crate::EdgeId),
    Loop(crate::EdgeId),
    Parallel(crate::EdgeId, crate::EdgeId),
    Boundary(NodeId, bool),
}
fn normalization_step(g: &Graph) -> Result<Option<Normalization>> {
    for (id, n) in g.nodes() {
        if n.kind == N::XSpider {
            return Ok(Some(Normalization::Color(id)));
        }
        if matches!(n.kind, N::Hadamard | N::Identity) {
            return Ok(Some(Normalization::Box(id)));
        }
    }
    let mut pairs = std::collections::BTreeMap::new();
    for (id, e) in g.edges() {
        let [a, b] = e.endpoints;
        if g.node(a)?.kind == N::Boundary || g.node(b)?.kind == N::Boundary {
            continue;
        }
        if a == b {
            return Ok(Some(Normalization::Loop(id)));
        }
        if e.kind == E::Plain {
            return Ok(Some(Normalization::Fuse(id)));
        }
        let pair = if a < b { (a, b) } else { (b, a) };
        if let Some(previous) = pairs.insert(pair, id) {
            return Ok(Some(Normalization::Parallel(previous, id)));
        }
    }
    for &boundary in g.inputs().iter().chain(g.outputs()) {
        let port = g.ports(boundary)?[0];
        let e = g.edge(port.edge)?;
        let neighbor = other(g, port)?;
        if e.kind == E::Hadamard || g.node(neighbor)?.kind == N::Boundary {
            return Ok(Some(Normalization::Boundary(boundary, false)));
        }
        let shared = g
            .ports(neighbor)?
            .into_iter()
            .filter(|p| {
                g.node(g.edge(p.edge).unwrap().endpoints[1 - p.end])
                    .unwrap()
                    .kind
                    == N::Boundary
            })
            .count()
            > 1;
        if shared {
            return Ok(Some(Normalization::Boundary(boundary, true)));
        }
    }
    Ok(None)
}
impl Normalization {
    fn apply(self, g: &mut Graph) -> Result<()> {
        match self {
            Self::Color(id) => {
                for port in g.ports(id)? {
                    let kind = toggle_kind(g.edge(port.edge)?.kind);
                    g.set_edge_kind(port.edge, kind)?;
                }
                g.flip_spider(id)?;
            }
            Self::Box(id) => {
                if g.node(id)?.kind == N::Hadamard {
                    let port = g.ports(id)?[0];
                    g.set_edge_kind(port.edge, toggle_kind(g.edge(port.edge)?.kind))?;
                }
                g.make_z(id, P::ZERO)?;
            }
            Self::Fuse(edge) => {
                let [a, b] = g.edge(edge)?.endpoints;
                add_phase(g, a, g.node(b)?.phase.ok_or(Error::InvalidPhase)?)?;
                for port in g.ports(b)? {
                    if port.edge != edge {
                        g.reconnect(port, a)?;
                    }
                }
                g.remove_node(b)?;
            }
            Self::Loop(edge) => {
                let e = g.remove_edge(edge)?;
                if e.kind == E::Hadamard {
                    add_phase(g, e.endpoints[0], P::new(1, 1)?)?;
                    g.multiply_scalar(C::inv_sqrt_two())?;
                }
            }
            Self::Parallel(a, b) => {
                g.remove_edge(a)?;
                g.remove_edge(b)?;
                g.multiply_scalar(C::new([1, 0, 0, 0], 1))?;
            }
            Self::Boundary(boundary, double) => {
                let port = g.ports(boundary)?[0];
                let e = g.remove_edge(port.edge)?;
                let neighbor = e.endpoints[1 - port.end];
                let site = g.node(boundary)?.site;
                let first = g.add_node(N::ZSpider, site, Some(P::ZERO))?;
                g.add_edge(boundary, first, E::Plain)?;
                if double {
                    let second = g.add_node(N::ZSpider, site, Some(P::ZERO))?;
                    g.add_edge(first, second, E::Hadamard)?;
                    g.add_edge(second, neighbor, E::Hadamard)?;
                } else {
                    g.add_edge(first, neighbor, e.kind)?;
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "../../tests/unit/graphlike.rs"]
mod tests;
