// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Conversion between ZX and ZH diagrams, and shared labels.
use super::{ZhDiagram, ZhKind, ZhNodeId};
use crate::error::within;
use crate::{
    Cyclotomic8 as C, EdgeKind, Error, GlobalFactor, Graph, NodeKind, RationalPhase as P, Result,
    algebra::ring::CyclotomicRing,
    arithmetic_tensor::{LabelProduct, SharedLabel},
};
use std::collections::BTreeMap;

impl ZhDiagram<CyclotomicRing> {
    /// Convert a placed ZX diagram, keeping every site. Spider phases must be multiples
    /// of 1/4; a phase becomes a one-legged H-box.
    pub fn from_graph(graph: &Graph) -> Result<Self> {
        graph.validate()?;
        let mut result = Self::new(CyclotomicRing, graph.space().clone())?;
        result.scalar = graph.factor().apply_to_cyclotomic8(graph.scalar())?;
        let mut ids = BTreeMap::new();
        for (id, node) in graph.nodes() {
            let kind = match node.kind {
                NodeKind::Boundary => ZhKind::Boundary,
                NodeKind::Hadamard => {
                    result.multiply_scalar(&C::inv_sqrt_two())?;
                    ZhKind::H(C::integer(-1))
                }
                _ => ZhKind::Z,
            };
            let new = result.add_node(kind, node.site)?;
            ids.insert(id, new);
            if let Some(phase) = node.phase.filter(|&p| p != P::ZERO) {
                let phase = result.add_node(ZhKind::H(C::from_phase(phase)?), node.site)?;
                result.connect(new, phase)?;
            }
        }
        for (_, edge) in graph.edges() {
            let [mut a, b] = edge.endpoints.map(|id| ids[&id]);
            let sites = edge.endpoints.map(|id| graph.node(id).map(|n| n.site));
            // Each X spider is a Z spider with a Hadamard on every leg.
            let x = edge
                .endpoints
                .map(|id| graph.node(id).map(|n| n.kind) == Ok(NodeKind::XSpider));
            let middle = edge.kind == EdgeKind::Hadamard;
            for (present, site) in [(x[0], &sites[0]), (middle, &sites[0]), (x[1], &sites[1])] {
                if present {
                    let h = result.add_node(ZhKind::H(C::integer(-1)), site.clone()?)?;
                    result.multiply_scalar(&C::inv_sqrt_two())?;
                    result.connect(a, h)?;
                    a = h;
                }
            }
            result.connect(a, b)?;
        }
        let map = |list: &[crate::NodeId]| list.iter().map(|id| ids[id]).collect();
        result.set_boundaries(map(graph.inputs()), map(graph.outputs()))?;
        Ok(result)
    }
    /// The product Y of shared labels left when every H-box is removed. The diagram needs
    /// a nonzero scalar, parameters in Z[exp(i pi/4)] with an odd sum of coefficients, and
    /// no Z spider without a boundary leg; `simplify` often removes those.
    ///
    /// Such parameters are 1 modulo the prime above two, so the diagram divided by its
    /// scalar reduces to Y there. Hence each cut rank of the diagram is at least the
    /// `cut_rank` of Y, and in dimensions one and two its cut-rank functional is at least
    /// the `weighted_length` of Y.
    pub fn shared_labels(&self) -> Result<ZhLabels> {
        let mut source = self.clone();
        source.normalize()?;
        if source.scalar == C::ZERO {
            return Err(Error::UnsupportedCoefficient);
        }
        let open = source.outputs.iter().chain(&source.inputs);
        let position: BTreeMap<_, _> = open.enumerate().map(|(k, &id)| (id, k)).collect();
        let mut labels = vec![];
        let mut axes = vec![];
        for (_, node) in source.nodes() {
            match &node.kind {
                ZhKind::Boundary => {}
                ZhKind::H(a) => {
                    let odd = a.coefficients().iter().filter(|c| *c % 2 != 0).count() % 2 == 1;
                    if a.exponent() != 0 || !odd {
                        return Err(Error::UnsupportedCoefficient);
                    }
                }
                ZhKind::Z => {
                    let mut legs: Vec<_> = node.legs.iter().collect();
                    legs.retain(|id| position.contains_key(id));
                    if legs.is_empty() {
                        return Err(Error::InvalidBoundary);
                    }
                    let sites = legs.iter().map(|id| source.nodes[id].site).collect();
                    axes.extend(legs.iter().map(|id| position[id]));
                    labels.push(SharedLabel {
                        dimension: 2,
                        sites,
                    });
                }
            }
        }
        let product = LabelProduct::new(source.space, labels)?;
        Ok(ZhLabels { product, axes })
    }
    /// Convert to a ZX diagram with rational phases. Every parameter must be a power of
    /// exp(i pi/4), or the box must have no legs. A box with n > 2 legs, or a two-legged
    /// box with a parameter other than -1, needs 2^n - n - 1 phase gadgets; `max_nodes`
    /// bounds the nodes of the result.
    pub fn to_graph(&self, max_nodes: usize) -> Result<Graph> {
        let mut source = self.clone();
        source.normalize()?;
        let mut graph = Graph::new(self.space.clone());
        graph.multiply_scalar(source.scalar)?;
        let link = |graph: &mut Graph, a, b| {
            let same = graph.node(a)?.site == graph.node(b)?.site;
            let kind = if same {
                EdgeKind::Plain
            } else {
                EdgeKind::Transport
            };
            graph.add_edge(a, b, kind)
        };
        let mut ids = BTreeMap::new();
        let mut phases = BTreeMap::new();
        for (id, node) in source.nodes() {
            let kind = match node.kind {
                ZhKind::Boundary => (NodeKind::Boundary, None),
                ZhKind::Z => (NodeKind::ZSpider, Some(P::ZERO)),
                ZhKind::H(_) => continue,
            };
            ids.insert(id, graph.add_node(kind.0, node.site, kind.1)?);
        }
        for &id in source.inputs.iter().chain(&source.outputs) {
            link(&mut graph, ids[&source.node(id)?.legs[0]], ids[&id])?;
        }
        for (_, node) in source.nodes() {
            let ZhKind::H(a) = node.kind else {
                continue;
            };
            let power = (0..8).find(|&k| C::omega(k) == a);
            let power = i128::from(power.ok_or(Error::UnsupportedCoefficient)?);
            let n = node.legs.len();
            let ends: Vec<_> = node.legs.iter().map(|z| ids[z]).collect();
            if let ([x, y], 4) = (&ends[..], power) {
                if graph.node(*x)?.site == graph.node(*y)?.site {
                    graph.add_edge(*x, *y, EdgeKind::Hadamard)?;
                } else {
                    let h = graph.add_node(NodeKind::Hadamard, node.site, None)?;
                    link(&mut graph, *x, h)?;
                    link(&mut graph, h, *y)?;
                }
                graph.multiply_factor(sqrt_two(1))?;
                continue;
            }
            // x1...xn = 2^(1-n) times the sum over T of (-1)^(|T|-1) (xor of T).
            let subsets = u32::try_from(n).ok().and_then(|n| 1usize.checked_shl(n));
            let room = max_nodes.saturating_sub(graph.node_count());
            // Two nodes for each subset with at least two elements.
            let subsets = subsets.ok_or(Error::ConstructionLimit(None))?;
            let added = Some((subsets - n - 1).saturating_mul(2));
            within(added, room, "max_nodes", Error::ConstructionLimit)?;
            let phase = P::new(power, 4 * (subsets as i128 / 2))?;
            for t in 1..subsets {
                let legs = || (0..n).filter(move |k| t >> k & 1 == 1).map(|k| ends[k]);
                let size = t.count_ones();
                let phase = if size % 2 == 1 {
                    phase
                } else {
                    phase.negated()
                };
                if size == 1 {
                    for id in legs() {
                        let total: &mut P = phases.entry(id).or_insert(P::ZERO);
                        *total = total.checked_add(phase)?;
                    }
                    continue;
                }
                // An X spider with k legs is 2^(1-k/2) on even inputs.
                let x = graph.add_node(NodeKind::XSpider, node.site, Some(P::ZERO))?;
                let leaf = graph.add_node(NodeKind::ZSpider, node.site, Some(phase))?;
                link(&mut graph, x, leaf)?;
                for id in legs() {
                    link(&mut graph, id, x)?;
                }
                graph.multiply_factor(sqrt_two(i128::from(size) - 1))?;
            }
        }
        for (id, phase) in phases {
            graph.set_phase(id, phase)?;
        }
        if graph.node_count() > max_nodes {
            return Err(Error::ConstructionLimit(Some("max_nodes")));
        }
        let map = |list: &[ZhNodeId]| list.iter().map(|id| ids[id]).collect();
        graph.set_boundaries(map(&source.inputs), map(&source.outputs))?;
        graph.validate()?;
        Ok(graph)
    }
}
/// Result of `shared_labels`.
#[derive(Debug, Clone, PartialEq)]
pub struct ZhLabels {
    pub product: LabelProduct,
    /// For each axis of the product, its position among the outputs followed by the inputs.
    pub axes: Vec<usize>,
}
fn sqrt_two(sqrt2_power: i128) -> GlobalFactor {
    GlobalFactor {
        sqrt2_power,
        phase: P::ZERO,
    }
}
