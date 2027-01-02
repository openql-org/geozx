// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Mutable simplification engine shared by reduction, extraction, and decomposition.
//!
//! All spiders are Z and all spider-spider edges are simple normalized H edges.
//! A boundary is an end attached to any spider by a plain or H edge. Changes queue
//! only the affected spiders, so a rewrite never scans the complete diagram.
mod decompose;
mod extract;
mod rules;
mod third_order;
pub(crate) use rules::Level;
pub use rules::Rule;

use crate::{
    Cyclotomic8 as C, EdgeKind, Error, GlobalFactor, Graph, NodeId, NodeKind, RationalPhase as P,
    Result, disjoint_set::Union, graphlike::GraphLike,
};
use std::collections::{BTreeMap, BTreeSet};

/// A source phase, or its negative, contributing to a spider phase.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Tag {
    pub source: usize,
    pub negated: bool,
}
/// The source diagram depends on tagged phases only through the signed sum of each
/// fixed group and a global phase; it does not depend on the phases in `unused`.
#[derive(Debug, Clone, Default)]
pub(crate) struct PhaseGroups {
    pub fixed: Vec<Vec<Tag>>,
    pub unused: Vec<Tag>,
    /// Integer coefficients of source phases in the extracted global phase.
    pub global: BTreeMap<usize, i128>,
}
pub(crate) fn is_clifford(phase: P) -> bool {
    phase.denominator() <= 2
}
#[derive(Debug, Clone, Copy)]
struct End {
    spider: usize,
    hadamard: bool,
}
#[derive(Debug, Clone)]
pub(crate) struct Net {
    near: Vec<BTreeSet<usize>>,
    phases: Vec<P>,
    alive: Vec<bool>,
    /// Boundary numbers attached to each spider; inputs precede outputs.
    attached: Vec<Vec<usize>>,
    ends: Vec<End>,
    inputs: usize,
    scalar: C,
    factor: GlobalFactor,
    tags: Vec<Vec<Tag>>,
    groups: PhaseGroups,
    pending: [BTreeSet<usize>; 3],
    gadgets: BTreeMap<Vec<usize>, usize>,
    rules: BTreeMap<Rule, usize>,
    work: usize,
}
impl Net {
    /// Normalize a complete graph on one site in one pass.
    pub fn new(
        graph: &Graph,
        mut tags: BTreeMap<NodeId, Vec<Tag>>,
        max_work: usize,
    ) -> Result<Self> {
        graph.validate()?;
        let site = graph.nodes().next().map(|(_, n)| n.site);
        let transport = graph.edges().any(|(_, e)| e.kind == EdgeKind::Transport);
        if transport || graph.nodes().any(|(_, n)| Some(n.site) != site) {
            return Err(Error::ExpectedOrdinaryZx);
        }
        let mut net = Self {
            near: vec![],
            phases: vec![],
            alive: vec![],
            attached: vec![],
            ends: vec![],
            inputs: graph.inputs().len(),
            scalar: graph.scalar(),
            factor: graph.factor(),
            tags: vec![],
            groups: PhaseGroups::default(),
            pending: Default::default(),
            gadgets: BTreeMap::new(),
            rules: BTreeMap::new(),
            work: max_work,
        };
        net.charge(graph.node_count().saturating_add(graph.edge_count()))?;
        let nodes: Vec<_> = graph.nodes().collect();
        let index: BTreeMap<_, _> = nodes.iter().enumerate().map(|(i, n)| (n.0, i)).collect();
        // An X spider is a Z spider with H on every leg; an H box is a zero-phase
        // spider with H on one leg.
        let mut boxes = BTreeSet::new();
        let mut wires = vec![];
        let mut fused = Union::new(nodes.len());
        for (_, edge) in graph.edges() {
            let ends = edge.endpoints.map(|id| index[&id]);
            let mut hadamard = edge.kind == EdgeKind::Hadamard;
            for end in ends {
                hadamard ^= match nodes[end].1.kind {
                    NodeKind::XSpider => true,
                    NodeKind::Hadamard => boxes.insert(end),
                    _ => false,
                };
            }
            let outside = ends.map(|end| nodes[end].1.kind == NodeKind::Boundary);
            if outside == [false, false] && !hadamard {
                fused.join(ends[0], ends[1]);
            } else {
                wires.push((ends, outside, hadamard));
            }
        }
        let mut spider = vec![usize::MAX; nodes.len()];
        for (i, (id, node)) in nodes.iter().enumerate() {
            if node.kind == NodeKind::Boundary {
                continue;
            }
            let root = fused.root(i);
            if root == i {
                spider[i] = net.add(P::ZERO, vec![]);
            }
            let into = spider[root];
            spider[i] = into;
            net.turn(into, node.phase.unwrap_or(P::ZERO))?;
            net.tags[into].extend(tags.remove(id).unwrap_or_default());
        }
        for i in 0..net.phases.len() {
            net.close_clifford_group(i);
        }
        let mut ends = vec![None; nodes.len()];
        for ([a, b], outside, hadamard) in wires {
            match outside {
                [false, false] => net.connect(spider[a], spider[b])?,
                [true, true] => {
                    let middle = net.add(P::ZERO, vec![]);
                    ends[a] = Some((middle, false));
                    ends[b] = Some((middle, hadamard));
                }
                [true, false] => ends[a] = Some((spider[b], hadamard)),
                [false, true] => ends[b] = Some((spider[a], hadamard)),
            }
        }
        for id in graph.inputs().iter().chain(graph.outputs()) {
            // Validation gives every boundary exactly one edge.
            let (spider, hadamard) = ends[index[id]].ok_or(Error::InvalidBoundary)?;
            net.attached[spider].push(net.ends.len());
            net.ends.push(End { spider, hadamard });
        }
        Ok(net)
    }
    fn charge(&mut self, cost: usize) -> Result<()> {
        self.work = self
            .work
            .checked_sub(cost)
            .ok_or(Error::GraphLikeLimit(Some("max_work")))?;
        Ok(())
    }
    pub fn work_left(&self) -> usize {
        self.work
    }
    pub fn rules(&self) -> &BTreeMap<Rule, usize> {
        &self.rules
    }
    /// Close the remaining groups and return the complete phase dependence.
    pub fn into_groups(mut self) -> PhaseGroups {
        let open = self.tags.into_iter().filter(|group| !group.is_empty());
        self.groups.fixed.extend(open);
        self.groups
    }
    fn spiders(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.alive.len()).filter(|&i| self.alive[i])
    }
    pub fn non_clifford(&self) -> usize {
        let phases = self.spiders().filter(|&i| !is_clifford(self.phases[i]));
        phases.count()
    }
    fn internal(&self, i: usize) -> bool {
        self.attached[i].is_empty()
    }
    fn pauli(&self, i: usize) -> bool {
        self.internal(i) && self.phases[i].denominator() == 1
    }
    fn touch(&mut self, i: usize) {
        for queue in &mut self.pending {
            queue.insert(i);
        }
    }
    fn add(&mut self, phase: P, tags: Vec<Tag>) -> usize {
        let i = self.phases.len();
        self.near.push(BTreeSet::new());
        self.phases.push(phase);
        self.alive.push(true);
        self.attached.push(vec![]);
        self.tags.push(tags);
        self.touch(i);
        i
    }
    /// Add or remove the edge a-b modulo two; true if it is now present.
    fn toggle(&mut self, a: usize, b: usize) -> Result<bool> {
        self.charge(1)?;
        let present = !self.near[a].remove(&b);
        if present {
            self.near[a].insert(b);
            self.near[b].insert(a);
        } else {
            self.near[b].remove(&a);
        }
        self.touch(a);
        self.touch(b);
        Ok(present)
    }
    /// Multiply by one normalized H edge between two spiders.
    fn connect(&mut self, a: usize, b: usize) -> Result<()> {
        if a == b {
            // An H self-loop is a phase pi with factor 1/sqrt(2).
            self.turn(a, P::new(1, 1)?)?;
            self.scale(-1, P::ZERO)
        } else if self.toggle(a, b)? {
            Ok(())
        } else {
            // Two parallel H edges cancel with factor one half.
            self.scale(-2, P::ZERO)
        }
    }
    /// Remove a spider without attached boundaries and return its former neighbors.
    fn remove(&mut self, a: usize) -> Result<Vec<usize>> {
        self.alive[a] = false;
        let old = std::mem::take(&mut self.near[a]);
        self.charge(old.len() + 1)?;
        for &b in &old {
            self.near[b].remove(&a);
            self.touch(b);
        }
        Ok(old.into_iter().collect())
    }
    fn turn(&mut self, a: usize, phase: P) -> Result<()> {
        self.phases[a] = self.phases[a].checked_add(phase)?;
        self.touch(a);
        Ok(())
    }
    fn scale(&mut self, sqrt2_power: i128, phase: P) -> Result<()> {
        self.factor = self
            .factor
            .checked_mul(GlobalFactor { sqrt2_power, phase })?;
        Ok(())
    }
    /// Later rules use the value of a Clifford phase, so its group cannot grow.
    fn close_clifford_group(&mut self, i: usize) {
        if is_clifford(self.phases[i]) && !self.tags[i].is_empty() {
            let group = std::mem::take(&mut self.tags[i]);
            self.groups.fixed.push(group);
        }
    }
    fn move_end(&mut self, boundary: usize, spider: usize, hadamard: bool) {
        let old = self.ends[boundary].spider;
        self.attached[old].retain(|&b| b != boundary);
        self.touch(old);
        self.attached[spider].push(boundary);
        self.touch(spider);
        self.ends[boundary] = End { spider, hadamard };
    }
    /// Separate a boundary from its spider by H H = 1 and a new zero spider.
    fn space_end(&mut self, boundary: usize) -> Result<usize> {
        let End { spider, hadamard } = self.ends[boundary];
        let fresh = self.add(P::ZERO, vec![]);
        self.toggle(spider, fresh)?;
        self.move_end(boundary, fresh, !hadamard);
        Ok(fresh)
    }
    /// Write a graph-like diagram with fresh identifiers in the space of `source`.
    pub fn to_graph_like(&self, source: &Graph) -> Result<GraphLike> {
        let mut graph = Graph::new(source.space().clone());
        let first = source.nodes().next().map(|(_, n)| n.site);
        let Some(site) = first.or_else(|| source.space().standard_site()) else {
            graph.multiply_scalar(self.scalar)?;
            graph.multiply_factor(self.factor)?;
            return GraphLike::new(graph);
        };
        let mut ids = BTreeMap::new();
        for i in self.spiders() {
            let id = graph.add_node(NodeKind::ZSpider, site, Some(self.phases[i]))?;
            ids.insert(i, id);
        }
        for i in self.spiders() {
            for j in self.near[i].range(i..) {
                graph.add_edge(ids[&i], ids[j], EdgeKind::Hadamard)?;
            }
        }
        let mut boundaries = vec![];
        let mut kept = BTreeSet::new();
        for end in &self.ends {
            let boundary = graph.add_node(NodeKind::Boundary, site, None)?;
            let mut last = ids[&end.spider];
            // Every boundary needs its own spider and a plain edge. The first plain one stays.
            let fresh = match end.hadamard {
                true => 1,
                false => 2 * usize::from(!kept.insert(end.spider)),
            };
            for _ in 0..fresh {
                let fresh = graph.add_node(NodeKind::ZSpider, site, Some(P::ZERO))?;
                graph.add_edge(last, fresh, EdgeKind::Hadamard)?;
                last = fresh;
            }
            graph.add_edge(boundary, last, EdgeKind::Plain)?;
            boundaries.push(boundary);
        }
        let outputs = boundaries.split_off(self.inputs);
        graph.set_boundaries(boundaries, outputs)?;
        graph.multiply_scalar(self.scalar)?;
        graph.multiply_factor(self.factor)?;
        GraphLike::new(graph)
    }
}
