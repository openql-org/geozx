// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! One bounded structural view for flow search, certificates, and pattern extraction.
use crate::error::within;
use crate::{Error, NodeId, NodeKind, Result, graphlike::GraphLike};
use std::collections::{BTreeMap, BTreeSet};
pub(crate) struct OpenGraph {
    pub(crate) vertices: Vec<NodeId>,
    pub(crate) index: BTreeMap<NodeId, usize>,
    pub(crate) inputs: BTreeSet<NodeId>,
    pub(crate) outputs: BTreeSet<NodeId>,
    pub(crate) input_order: Vec<NodeId>,
    pub(crate) output_order: Vec<NodeId>,
    pub(crate) adjacency: Vec<Vec<bool>>,
}
impl OpenGraph {
    pub(crate) fn new(
        graph: &GraphLike,
        max_vertices: usize,
        remaining: &mut usize,
        limit_error: fn(Option<&'static str>) -> Error,
    ) -> Result<Self> {
        let graph = graph.graph();
        let count = graph
            .nodes()
            .filter(|(_, n)| n.kind == NodeKind::ZSpider)
            .count();
        within(Some(count), max_vertices, "max_vertices", limit_error)?;
        let cost = count
            .checked_mul(count)
            .and_then(|n| n.checked_add(graph.node_count()))
            .and_then(|n| n.checked_add(graph.edge_count()));
        *remaining -= within(cost, *remaining, "max_work", limit_error)?;
        let vertices: Vec<_> = graph
            .nodes()
            .filter(|(_, n)| n.kind == NodeKind::ZSpider)
            .map(|(id, _)| id)
            .collect();
        let index: BTreeMap<_, _> = vertices
            .iter()
            .enumerate()
            .map(|(i, &id)| (id, i))
            .collect();
        let mut adjacency = vec![vec![false; count]; count];
        let mut attachments = BTreeMap::new();
        for (_, edge) in graph.edges() {
            let [a, b] = edge.endpoints;
            match (index.get(&a), index.get(&b)) {
                (Some(&a), Some(&b)) => {
                    adjacency[a][b] = true;
                    adjacency[b][a] = true;
                }
                (Some(_), None) => {
                    attachments.insert(b, a);
                }
                _ => {
                    attachments.insert(a, b);
                }
            }
        }
        let input_order: Vec<_> = graph.inputs().iter().map(|b| attachments[b]).collect();
        let output_order: Vec<_> = graph.outputs().iter().map(|b| attachments[b]).collect();
        Ok(Self {
            inputs: input_order.iter().copied().collect(),
            outputs: output_order.iter().copied().collect(),
            vertices,
            index,
            adjacency,
            input_order,
            output_order,
        })
    }
    pub(crate) fn adjacent(&self, a: NodeId, b: NodeId) -> bool {
        self.adjacency[self.index[&a]][self.index[&b]]
    }
}
