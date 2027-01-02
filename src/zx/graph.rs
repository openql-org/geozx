// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Open ZX diagrams as graphs with a site for every node, parallel edges, and self-loops.
use crate::{Cyclotomic8, GlobalFactor};
use crate::{Error, EuclideanSpace, RationalPhase, Result, SiteId};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(pub(crate) u64);
impl NodeId {
    pub fn index(self) -> u64 {
        self.0
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EdgeId(pub(crate) u64);
impl EdgeId {
    pub fn index(self) -> u64 {
        self.0
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NodeKind {
    Boundary,
    ZSpider,
    XSpider,
    Hadamard,
    Identity,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EdgeKind {
    Plain,
    Hadamard,
    Transport,
}
/// An incidence is uniquely identified even when both ends belong to one node.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Port {
    pub edge: EdgeId,
    pub end: usize,
}
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct LayoutPoint {
    x: f64,
    y: f64,
}
impl LayoutPoint {
    pub fn new(x: f64, y: f64) -> Result<Self> {
        if !x.is_finite() || !y.is_finite() {
            return Err(Error::NonFiniteCoordinate);
        }
        Ok(Self { x, y })
    }
    pub fn coordinates(self) -> [f64; 2] {
        [self.x, self.y]
    }
}
#[derive(Debug, Clone, PartialEq)]
pub struct Node {
    pub kind: NodeKind,
    pub site: SiteId,
    pub phase: Option<RationalPhase>,
    pub layout: Option<LayoutPoint>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Edge {
    pub endpoints: [NodeId; 2],
    pub kind: EdgeKind,
}

/// Undirected qubit tensor graph; ordered input/output lists orient its boundary.
/// Builders may be temporarily incomplete; call `validate` before consumption.
#[derive(Debug, Clone, PartialEq)]
pub struct Graph {
    space: EuclideanSpace,
    nodes: BTreeMap<NodeId, Node>,
    edges: BTreeMap<EdgeId, Edge>,
    /// Ascending ports of every node that has any; determined by `edges`.
    incidence: BTreeMap<NodeId, Vec<Port>>,
    inputs: Vec<NodeId>,
    outputs: Vec<NodeId>,
    scalar: Cyclotomic8,
    factor: GlobalFactor,
    next_node: u64,
    next_edge: u64,
}
impl Graph {
    pub fn new(space: EuclideanSpace) -> Self {
        Self {
            space,
            nodes: BTreeMap::new(),
            edges: BTreeMap::new(),
            incidence: BTreeMap::new(),
            inputs: vec![],
            outputs: vec![],
            scalar: Cyclotomic8::ONE,
            factor: GlobalFactor::ONE,
            next_node: 0,
            next_edge: 0,
        }
    }
    /// Coefficient part of the global scalar; always use together with factor().
    pub fn scalar(&self) -> Cyclotomic8 {
        self.scalar
    }
    /// Deferred exact normalization. The complete multiplier is scalar() * factor().
    pub fn factor(&self) -> GlobalFactor {
        self.factor
    }
    /// Retain powers/phases when bounded coefficient expansion cannot represent them.
    pub fn multiply_factor(&mut self, value: GlobalFactor) -> Result<()> {
        let factor = self.factor.checked_mul(value)?;
        if let Ok(scalar) = factor.apply_to_cyclotomic8(self.scalar) {
            self.scalar = scalar;
            self.factor = GlobalFactor::ONE;
        } else {
            self.factor = factor;
        }
        Ok(())
    }
    /// Multiply exactly; powers of sqrt(2) that do not fit scalar() move to factor().
    pub fn multiply_scalar(&mut self, value: Cyclotomic8) -> Result<()> {
        let (scalar, factor) = self.factor.multiply_coefficients(self.scalar, value)?;
        self.scalar = scalar;
        self.factor = factor;
        Ok(())
    }
    /// Conjugate phases/scalar and exchange ordered inputs and outputs.
    /// Preserves graph IDs, geometry, layout, incidences, and allocation counters.
    pub fn adjoint(&self) -> Result<Self> {
        self.validate()?;
        let mut result = self.clone();
        result.scalar = self.scalar.conjugate()?;
        result.factor = self.factor.conjugate();
        for node in result.nodes.values_mut() {
            node.phase = node.phase.map(RationalPhase::negated);
        }
        std::mem::swap(&mut result.inputs, &mut result.outputs);
        Ok(result)
    }
    pub fn space(&self) -> &EuclideanSpace {
        &self.space
    }
    pub fn space_mut(&mut self) -> &mut EuclideanSpace {
        &mut self.space
    }
    pub fn node(&self, id: NodeId) -> Result<&Node> {
        self.nodes.get(&id).ok_or(Error::UnknownNode)
    }
    pub fn edge(&self, id: EdgeId) -> Result<&Edge> {
        self.edges.get(&id).ok_or(Error::UnknownEdge)
    }
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }
    pub fn edge_count(&self) -> usize {
        self.edges.len()
    }
    fn attach(&mut self, port: Port, node: NodeId) {
        let ports = self.incidence.entry(node).or_default();
        let at = ports.partition_point(|&p| p < port);
        ports.insert(at, port);
    }
    fn detach(&mut self, port: Port, node: NodeId) {
        let ports = self.incidence.entry(node).or_default();
        ports.retain(|&p| p != port);
        if ports.is_empty() {
            self.incidence.remove(&node);
        }
    }
    fn take_edge(&mut self, id: EdgeId) -> Option<Edge> {
        let edge = self.edges.remove(&id)?;
        for (end, &node) in edge.endpoints.iter().enumerate() {
            self.detach(Port { edge: id, end }, node);
        }
        Some(edge)
    }
    /// Insert or replace an edge together with its incidences.
    fn put_edge(&mut self, id: EdgeId, edge: Edge) {
        self.take_edge(id);
        for (end, &node) in edge.endpoints.iter().enumerate() {
            self.attach(Port { edge: id, end }, node);
        }
        self.edges.insert(id, edge);
    }
    pub(crate) fn allocation_cursor(&self) -> (u64, u64) {
        (self.next_node, self.next_edge)
    }
    pub(crate) fn commit_diagram_patch(&mut self, patch: crate::construction::Patch) {
        self.next_node = patch.next_node;
        self.next_edge = patch.next_edge;
        for (id, node) in patch.nodes {
            self.nodes.insert(id, node);
        }
        for (id, edge) in patch.edges {
            self.put_edge(id, edge);
        }
        for (id, node) in patch.node_edits {
            self.nodes.insert(id, node);
        }
        for (id, edge) in patch.edge_edits {
            self.put_edge(id, edge);
        }
    }
    pub(crate) fn finish_diagram_outputs(&mut self, outputs: Vec<NodeId>) {
        self.outputs = outputs;
    }

    pub fn nodes(&self) -> impl Iterator<Item = (NodeId, &Node)> {
        self.nodes.iter().map(|(&id, n)| (id, n))
    }
    pub fn edges(&self) -> impl Iterator<Item = (EdgeId, &Edge)> {
        self.edges.iter().map(|(&id, e)| (id, e))
    }
    pub fn inputs(&self) -> &[NodeId] {
        &self.inputs
    }
    pub fn outputs(&self) -> &[NodeId] {
        &self.outputs
    }
    pub fn add_node(
        &mut self,
        kind: NodeKind,
        site: SiteId,
        phase: Option<RationalPhase>,
    ) -> Result<NodeId> {
        self.space.site(site)?;
        Self::check_phase(kind, phase)?;
        let next = self
            .next_node
            .checked_add(1)
            .ok_or(Error::ArithmeticOverflow)?;
        let id = NodeId(self.next_node);
        self.nodes.insert(
            id,
            Node {
                kind,
                site,
                phase,
                layout: None,
            },
        );
        self.next_node = next;
        Ok(id)
    }
    fn check_phase(kind: NodeKind, phase: Option<RationalPhase>) -> Result<()> {
        if matches!(kind, NodeKind::ZSpider | NodeKind::XSpider) != phase.is_some() {
            return Err(Error::InvalidPhase);
        }
        Ok(())
    }
    pub fn set_layout(&mut self, id: NodeId, layout: Option<LayoutPoint>) -> Result<()> {
        self.nodes.get_mut(&id).ok_or(Error::UnknownNode)?.layout = layout;
        Ok(())
    }
    pub fn add_edge(&mut self, a: NodeId, b: NodeId, kind: EdgeKind) -> Result<EdgeId> {
        if self.node(a)?.site != self.node(b)?.site && kind != EdgeKind::Transport {
            return Err(Error::NonLocalEdge);
        }
        let next = self
            .next_edge
            .checked_add(1)
            .ok_or(Error::ArithmeticOverflow)?;
        let id = EdgeId(self.next_edge);
        self.put_edge(
            id,
            Edge {
                endpoints: [a, b],
                kind,
            },
        );
        self.next_edge = next;
        Ok(id)
    }
    /// Append to a privately owned, valid circuit graph. All fallible checks are
    /// completed before editing; cached output incidences avoid scanning edges.
    pub(crate) fn append_gate(
        &mut self,
        plan: &crate::construction::GatePlan,
        ports: &mut [Port],
    ) -> Result<()> {
        let factor = self.factor.checked_mul(plan.factor)?;
        let (scalar, factor) = if let Ok(value) = factor.apply_to_cyclotomic8(self.scalar) {
            (value, GlobalFactor::ONE)
        } else {
            (self.scalar, factor)
        };
        let next_node = self
            .next_node
            .checked_add(plan.nodes.len() as u64)
            .ok_or(Error::ArithmeticOverflow)?;
        let next_edge = self
            .next_edge
            .checked_add(plan.nodes.len() as u64 + u64::from(plan.connect))
            .ok_or(Error::ArithmeticOverflow)?;
        let mut edits = vec![];
        for (i, &(qubit, kind, phase, site)) in plan.nodes.iter().enumerate() {
            let port = ports[qubit];
            let edge = self.edge(port.edge)?.clone();
            edits.push((
                qubit,
                kind,
                phase,
                site,
                port,
                edge,
                NodeId(self.next_node + i as u64),
                EdgeId(self.next_edge + i as u64),
            ));
        }
        // The plan and output incidences come exclusively from Circuit, whose
        // graph has no mutable public accessor. No fallible work follows here.
        for &(qubit, kind, phase, site, port, ref edge, node, fresh_edge) in &edits {
            let mut edge = edge.clone();
            edge.endpoints[port.end] = node;
            self.put_edge(port.edge, edge);
            self.nodes.insert(
                node,
                Node {
                    kind,
                    site,
                    phase,
                    layout: None,
                },
            );
            self.put_edge(
                fresh_edge,
                Edge {
                    endpoints: [node, self.outputs[qubit]],
                    kind: EdgeKind::Plain,
                },
            );
            ports[qubit] = Port {
                edge: fresh_edge,
                end: 1,
            };
        }
        if plan.connect {
            self.put_edge(
                EdgeId(next_edge - 1),
                Edge {
                    endpoints: [edits[0].6, edits[1].6],
                    kind: EdgeKind::Plain,
                },
            );
        }
        self.next_node = next_node;
        self.next_edge = next_edge;
        self.scalar = scalar;
        self.factor = factor;
        Ok(())
    }
    /// Extend a valid circuit output, reserving IDs before the atomic edit.
    pub(crate) fn transport_output(&mut self, index: usize, destination: SiteId) -> Result<Port> {
        self.space.site(destination)?;
        let next_node = self
            .next_node
            .checked_add(1)
            .ok_or(Error::ArithmeticOverflow)?;
        let next_edge = self
            .next_edge
            .checked_add(1)
            .ok_or(Error::ArithmeticOverflow)?;
        let previous = self.outputs[index];
        let mut old_node = self.node(previous)?.clone();
        old_node.kind = NodeKind::Identity;
        let output = NodeId(self.next_node);
        let edge = EdgeId(self.next_edge);
        self.nodes.insert(previous, old_node);
        self.nodes.insert(
            output,
            Node {
                kind: NodeKind::Boundary,
                site: destination,
                phase: None,
                layout: None,
            },
        );
        self.put_edge(
            edge,
            Edge {
                endpoints: [previous, output],
                kind: EdgeKind::Transport,
            },
        );
        self.outputs[index] = output;
        self.next_node = next_node;
        self.next_edge = next_edge;
        Ok(Port { edge, end: 1 })
    }
    fn check_composition_space(&self, rhs: &Self) -> Result<()> {
        self.validate()?;
        rhs.validate()?;
        if self.space != rhs.space {
            return Err(Error::SpaceMismatch);
        }
        Ok(())
    }
    /// Import rhs into a private result, retaining sites and assigning fresh graph IDs.
    fn import_graph(&mut self, rhs: &Self) -> Result<BTreeMap<NodeId, NodeId>> {
        self.multiply_scalar(rhs.scalar)?;
        self.multiply_factor(rhs.factor)?;
        let mut mapping = BTreeMap::new();
        for (old, node) in rhs.nodes() {
            let new = self.add_node(node.kind, node.site, node.phase)?;
            self.set_layout(new, node.layout)?;
            mapping.insert(old, new);
        }
        for (_, edge) in rhs.edges() {
            self.add_edge(
                mapping[&edge.endpoints[0]],
                mapping[&edge.endpoints[1]],
                edge.kind,
            )?;
        }
        Ok(mapping)
    }
    /// Compose after explicitly merging compatible site registries by site identity.
    pub fn compose_compatible(&self, rhs: &Self) -> Result<Self> {
        let space = self.space.merged(&rhs.space)?;
        let mut a = self.clone();
        let mut b = rhs.clone();
        a.space = space.clone();
        b.space = space;
        a.compose(&b)
    }
    pub fn tensor_compatible(&self, rhs: &Self) -> Result<Self> {
        let space = self.space.merged(&rhs.space)?;
        let mut a = self.clone();
        let mut b = rhs.clone();
        a.space = space.clone();
        b.space = space;
        a.tensor(&b)
    }
    pub(crate) fn place_interfaces(&mut self, inputs: &[SiteId], outputs: &[SiteId]) -> Result<()> {
        if inputs.len() != self.inputs.len() || outputs.len() != self.outputs.len() {
            return Err(Error::BoundaryTypeMismatch);
        }
        for (&id, &site) in self
            .inputs
            .iter()
            .chain(&self.outputs)
            .zip(inputs.iter().chain(outputs))
        {
            self.space.site(site)?;
            if self
                .ports(id)?
                .iter()
                .any(|p| self.edge(p.edge).unwrap().kind == EdgeKind::Hadamard)
            {
                return Err(Error::ExpectedOrdinaryZx);
            }
        }
        for (&id, &site) in self
            .inputs
            .iter()
            .chain(&self.outputs)
            .zip(inputs.iter().chain(outputs))
        {
            self.nodes.get_mut(&id).unwrap().site = site;
        }
        for edge in self.edges.values_mut() {
            if self.nodes[&edge.endpoints[0]].kind == NodeKind::Boundary
                || self.nodes[&edge.endpoints[1]].kind == NodeKind::Boundary
            {
                edge.kind =
                    if self.nodes[&edge.endpoints[0]].site == self.nodes[&edge.endpoints[1]].site {
                        EdgeKind::Plain
                    } else {
                        EdgeKind::Transport
                    };
            }
        }
        Ok(())
    }
    /// Move an internal tensor with only identity/transport incidences, atomically.
    pub fn relocate_node(&mut self, id: NodeId, destination: SiteId) -> Result<()> {
        self.validate()?;
        self.move_node(id, destination)
    }
    /// `relocate_node` in a graph that is known to be valid, at the cost of one neighborhood.
    pub(crate) fn move_node(&mut self, id: NodeId, destination: SiteId) -> Result<()> {
        self.space.site(destination)?;
        if self.node(id)?.kind == NodeKind::Boundary
            || self
                .ports(id)?
                .iter()
                .any(|p| self.edge(p.edge).unwrap().kind == EdgeKind::Hadamard)
        {
            return Err(Error::InvalidGraphRewrite);
        }
        self.nodes.get_mut(&id).unwrap().site = destination;
        for port in self.ports(id)? {
            let edge = self.edges.get_mut(&port.edge).ok_or(Error::UnknownEdge)?;
            edge.kind =
                if self.nodes[&edge.endpoints[0]].site == self.nodes[&edge.endpoints[1]].site {
                    EdgeKind::Plain
                } else {
                    EdgeKind::Transport
                };
        }
        Ok(())
    }
    /// Parallel composition in one explicitly shared site table; no translation or rewriting.
    /// self's boundary lists come first. rhs receives fresh node and edge IDs.
    pub fn tensor(&self, rhs: &Self) -> Result<Self> {
        self.check_composition_space(rhs)?;
        let mut combined = self.clone();
        let mapping = combined.import_graph(rhs)?;
        let mut inputs = self.inputs.clone();
        inputs.extend(rhs.inputs.iter().map(|id| mapping[id]));
        let mut outputs = self.outputs.clone();
        outputs.extend(rhs.outputs.iter().map(|id| mapping[id]));
        combined.set_boundaries(inputs, outputs)?;
        combined.validate()?;
        Ok(combined)
    }
    /// Connect each output to the input with the same position. The value of the closed
    /// diagram is the trace of the map, with the scalar of the graph. Different numbers of
    /// inputs and outputs are a `BoundaryTypeMismatch`, and different sites a `NonLocalEdge`.
    pub fn trace(mut self) -> Result<Self> {
        if self.inputs.len() != self.outputs.len() {
            return Err(Error::BoundaryTypeMismatch);
        }
        let pairs = std::mem::take(&mut self.outputs).into_iter();
        for (output, input) in pairs.zip(std::mem::take(&mut self.inputs)) {
            for id in [output, input] {
                self.nodes.get_mut(&id).ok_or(Error::UnknownNode)?.kind = NodeKind::Identity;
            }
            self.add_edge(output, input, EdgeKind::Plain)?;
        }
        self.validate()?;
        Ok(self)
    }
    /// Sequential composition self after rhs, requiring identical ordered interface sites.
    /// Glued boundaries become identity nodes joined by Plain edges, so all original
    /// transport generators and their additive realization costs are retained.
    pub fn compose(&self, rhs: &Self) -> Result<Self> {
        self.check_composition_space(rhs)?;
        if self.inputs.len() != rhs.outputs.len() {
            return Err(Error::BoundaryTypeMismatch);
        }
        for (&left, &right) in self.inputs.iter().zip(&rhs.outputs) {
            if self.node(left)?.site != rhs.node(right)?.site {
                return Err(Error::BoundaryTypeMismatch);
            }
        }
        let mut combined = self.clone();
        let mapping = combined.import_graph(rhs)?;
        for (&left, right) in self.inputs.iter().zip(&rhs.outputs) {
            let right = mapping[right];
            combined
                .nodes
                .get_mut(&left)
                .ok_or(Error::UnknownNode)?
                .kind = NodeKind::Identity;
            combined
                .nodes
                .get_mut(&right)
                .ok_or(Error::UnknownNode)?
                .kind = NodeKind::Identity;
            combined.add_edge(left, right, EdgeKind::Plain)?;
        }
        let inputs = rhs.inputs.iter().map(|id| mapping[id]).collect();
        combined.set_boundaries(inputs, self.outputs.clone())?;
        combined.validate()?;
        Ok(combined)
    }
    pub(crate) fn set_edge_kind(&mut self, id: EdgeId, kind: EdgeKind) -> Result<()> {
        let e = self.edge(id)?;
        if kind != EdgeKind::Transport
            && self.node(e.endpoints[0])?.site != self.node(e.endpoints[1])?.site
        {
            return Err(Error::NonLocalEdge);
        }
        self.edges.get_mut(&id).ok_or(Error::UnknownEdge)?.kind = kind;
        Ok(())
    }
    /// Explicit quotient of all sites to the unique R^0 site; transport becomes identity.
    /// Keeps node/edge IDs, boundary order, layout and the exact scalar.
    pub fn forget_geometry(&self) -> Result<Self> {
        self.validate()?;
        let mut ordinary = self.clone();
        ordinary.space = EuclideanSpace::new(0);
        let site = SiteId(0);
        for node in ordinary.nodes.values_mut() {
            node.site = site;
        }
        for edge in ordinary.edges.values_mut() {
            if edge.kind == EdgeKind::Transport {
                edge.kind = EdgeKind::Plain;
            }
        }
        ordinary.validate()?;
        Ok(ordinary)
    }
    /// Place an ordinary R^0 ZX graph at one explicitly selected site.
    /// Inputs containing transport generators are not ordinary ZX syntax.
    pub fn embed_at(&self, space: EuclideanSpace, site: SiteId) -> Result<Self> {
        self.validate()?;
        if self.space.dimension() != 0 || self.edges().any(|(_, e)| e.kind == EdgeKind::Transport) {
            return Err(Error::ExpectedOrdinaryZx);
        }
        space.validate()?;
        space.site(site)?;
        let mut embedded = self.clone();
        embedded.space = space;
        for node in embedded.nodes.values_mut() {
            node.site = site;
        }
        embedded.validate()?;
        Ok(embedded)
    }
    /// Embed geometric coordinates without altering topology, site identity or layout.
    pub fn isometric_embed(&self, dimension: usize) -> Result<Self> {
        self.validate()?;
        let mut embedded = self.clone();
        embedded.space = self.space.isometric_embed(dimension)?;
        embedded.validate()?;
        Ok(embedded)
    }
    pub(crate) fn make_z(&mut self, id: NodeId, phase: RationalPhase) -> Result<()> {
        let node = self.nodes.get_mut(&id).ok_or(Error::UnknownNode)?;
        node.kind = NodeKind::ZSpider;
        node.phase = Some(phase);
        Ok(())
    }
    pub(crate) fn flip_spider(&mut self, id: NodeId) -> Result<()> {
        let node = self.nodes.get_mut(&id).ok_or(Error::UnknownNode)?;
        node.kind = match node.kind {
            NodeKind::ZSpider => NodeKind::XSpider,
            NodeKind::XSpider => NodeKind::ZSpider,
            _ => return Err(Error::InvalidPhase),
        };
        Ok(())
    }
    pub fn set_phase(&mut self, id: NodeId, phase: RationalPhase) -> Result<()> {
        let node = self.nodes.get_mut(&id).ok_or(Error::UnknownNode)?;
        Self::check_phase(node.kind, Some(phase))?;
        node.phase = Some(phase);
        Ok(())
    }
    /// Internal rewiring retains edge identity and the other incidence.
    pub(crate) fn reconnect(&mut self, port: Port, node: NodeId) -> Result<()> {
        let other = self.edge(port.edge)?.endpoints[1 - port.end];
        let kind = self.edge(port.edge)?.kind;
        if self.node(node)?.site != self.node(other)?.site && kind != EdgeKind::Transport {
            return Err(Error::NonLocalEdge);
        }
        let mut edge = self.edge(port.edge)?.clone();
        edge.endpoints[port.end] = node;
        self.put_edge(port.edge, edge);
        Ok(())
    }
    pub fn remove_edge(&mut self, id: EdgeId) -> Result<Edge> {
        self.take_edge(id).ok_or(Error::UnknownEdge)
    }
    /// Removes the node and every incident edge and boundary reference. IDs are never reused.
    pub fn remove_node(&mut self, id: NodeId) -> Result<Node> {
        let node = self.nodes.remove(&id).ok_or(Error::UnknownNode)?;
        for port in self.incidence.get(&id).cloned().unwrap_or_default() {
            self.take_edge(port.edge);
        }
        self.inputs.retain(|&n| n != id);
        self.outputs.retain(|&n| n != id);
        Ok(node)
    }
    /// Number of incidences; a self-loop has two, and an unknown node none.
    pub(crate) fn degree(&self, node: NodeId) -> usize {
        self.incidence.get(&node).map_or(0, Vec::len)
    }
    /// Edges that were allocated since the cursor had this value.
    pub(crate) fn edges_from(&self, next: u64) -> impl Iterator<Item = (EdgeId, &Edge)> {
        self.edges.range(EdgeId(next)..).map(|(&id, e)| (id, e))
    }
    /// Incidences in ascending order of edge, then end.
    pub fn ports(&self, node: NodeId) -> Result<Vec<Port>> {
        self.node(node)?;
        Ok(self.incidence.get(&node).cloned().unwrap_or_default())
    }
    fn check_boundaries(&self, inputs: &[NodeId], outputs: &[NodeId]) -> Result<()> {
        let mut seen = BTreeSet::new();
        for &id in inputs.iter().chain(outputs) {
            if self.node(id)?.kind != NodeKind::Boundary || !seen.insert(id) {
                return Err(Error::InvalidBoundary);
            }
        }
        if self
            .nodes()
            .any(|(id, n)| n.kind == NodeKind::Boundary && !seen.contains(&id))
        {
            return Err(Error::InvalidBoundary);
        }
        Ok(())
    }
    /// Every boundary occurs exactly once across both lists. Failure leaves lists intact.
    pub fn set_boundaries(&mut self, inputs: Vec<NodeId>, outputs: Vec<NodeId>) -> Result<()> {
        self.check_boundaries(&inputs, &outputs)?;
        self.inputs = inputs;
        self.outputs = outputs;
        Ok(())
    }
    pub fn validate(&self) -> Result<()> {
        self.space.validate()?;
        self.check_boundaries(&self.inputs, &self.outputs)?;
        let mut degrees: BTreeMap<_, usize> = self.nodes.keys().map(|&id| (id, 0)).collect();
        for e in self.edges.values() {
            if self.node(e.endpoints[0])?.site != self.node(e.endpoints[1])?.site
                && e.kind != EdgeKind::Transport
            {
                return Err(Error::NonLocalEdge);
            }
            for id in e.endpoints {
                *degrees.get_mut(&id).ok_or(Error::UnknownNode)? += 1;
            }
        }
        for (id, n) in self.nodes() {
            self.space.site(n.site)?;
            Self::check_phase(n.kind, n.phase)?;
            let expected = match n.kind {
                NodeKind::Boundary => Some(1),
                NodeKind::Hadamard | NodeKind::Identity => Some(2),
                _ => None,
            };
            if let Some(expected) = expected {
                let actual = degrees[&id];
                if actual != expected {
                    return Err(Error::InvalidArity { expected, actual });
                }
            }
        }
        Ok(())
    }
}
impl Default for Graph {
    fn default() -> Self {
        Self::new(EuclideanSpace::new(0))
    }
}

#[cfg(test)]
#[path = "../../tests/unit/graph.rs"]
pub(crate) mod tests;
