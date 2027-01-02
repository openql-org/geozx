// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use super::GraphGadgetOptions;
use crate::{Error, NodeId, RationalPhase, Result, graphlike::GraphLike, open_graph::OpenGraph};
use std::collections::BTreeMap;

pub(super) struct Gadget {
    pub axel: NodeId,
    pub leaf: NodeId,
    pub support: Vec<NodeId>,
}
pub(super) fn charge(remaining: &mut usize, cost: usize) -> Result<()> {
    *remaining = remaining
        .checked_sub(cost)
        .ok_or(Error::GraphLikeLimit(Some("max_work")))?;
    Ok(())
}
pub(super) fn find_pair(
    graph: &GraphLike,
    options: GraphGadgetOptions,
    work: &mut usize,
) -> Result<Option<(Gadget, Gadget)>> {
    let open = OpenGraph::new(graph, options.max_vertices, work, Error::GraphLikeLimit)?;
    let n = open.vertices.len();
    charge(work, n.checked_mul(n).ok_or(Error::GraphLikeLimit(None))?)?;
    let degrees: Vec<usize> = open
        .adjacency
        .iter()
        .map(|row| row.iter().filter(|&&b| b).count())
        .collect();
    let mut groups: BTreeMap<Vec<NodeId>, Gadget> = BTreeMap::new();
    for (i, &leaf) in open.vertices.iter().enumerate() {
        if degrees[i] != 1
            || open.inputs.contains(&leaf)
            || open.outputs.contains(&leaf)
            || graph.graph().node(leaf)?.phase == Some(RationalPhase::ZERO)
        {
            continue;
        }
        charge(work, n.checked_mul(2).ok_or(Error::GraphLikeLimit(None))?)?;
        let a = open.adjacency[i].iter().position(|&b| b).unwrap();
        let axel = open.vertices[a];
        if degrees[a] < 2
            || open.inputs.contains(&axel)
            || open.outputs.contains(&axel)
            || graph.graph().node(axel)?.phase != Some(RationalPhase::ZERO)
        {
            continue;
        }
        let support: Vec<_> = open
            .vertices
            .iter()
            .enumerate()
            .filter_map(|(j, &id)| (j != i && open.adjacency[a][j]).then_some(id))
            .collect();
        let current = Gadget {
            axel,
            leaf,
            support: support.clone(),
        };
        if let Some(previous) = groups.remove(&support) {
            return Ok(Some((previous, current)));
        }
        groups.insert(support, current);
    }
    Ok(None)
}
