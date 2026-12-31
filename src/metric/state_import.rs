// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::{CutState, StateKind};
use crate::{
    BinaryMatrix, EdgeKind, Error, Graph, NodeKind, RankLimits, RationalPhase as P, Result,
    disjoint_set::Union,
};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn from_graph(graph: &Graph, limits: RankLimits) -> Result<CutState> {
    graph.validate()?;
    if !graph.inputs().is_empty() || graph.scalar() == crate::Cyclotomic8::ZERO {
        return Err(Error::InvalidGraphState);
    }
    let ports = graph.edge_count().checked_mul(2).ok_or(Error::RankLimit)?;
    let entries = graph
        .outputs()
        .len()
        .checked_mul(graph.outputs().len())
        .ok_or(Error::RankLimit)?;
    let work = graph
        .node_count()
        .checked_add(graph.edge_count())
        .and_then(|n| n.checked_add(graph.outputs().len()))
        .and_then(|n| n.checked_mul(ports.saturating_add(1)))
        .ok_or(Error::RankLimit)?;
    if ports > limits.max_entries || entries > limits.max_entries || work > limits.max_work {
        return Err(Error::RankLimit);
    }
    let mut union = Union::new(ports);
    let mut legs: BTreeMap<_, Vec<usize>> = graph.nodes().map(|(id, _)| (id, vec![])).collect();
    let mut h = vec![];
    for (i, (_, edge)) in graph.edges().enumerate() {
        legs.get_mut(&edge.endpoints[0]).unwrap().push(2 * i);
        legs.get_mut(&edge.endpoints[1]).unwrap().push(2 * i + 1);
        if edge.kind == EdgeKind::Hadamard {
            h.push((2 * i, 2 * i + 1));
        } else {
            union.join(2 * i, 2 * i + 1);
        }
    }
    for (id, node) in graph.nodes() {
        match node.kind {
            NodeKind::ZSpider | NodeKind::Identity => {
                if let Some(&first) = legs[&id].first() {
                    for &leg in &legs[&id][1..] {
                        union.join(first, leg);
                    }
                } else if node.phase == Some(P::new(1, 1)?) {
                    return Err(Error::InvalidGraphState);
                }
            }
            NodeKind::Boundary => {}
            NodeKind::Hadamard => h.push((legs[&id][0], legs[&id][1])),
            _ => return Err(Error::InvalidGraphState),
        }
    }
    let mut index = BTreeMap::new();
    let mut groups = vec![];
    for output in graph.outputs() {
        let root = union.root(legs[output][0]);
        let next = index.len();
        let g = *index.entry(root).or_insert(next);
        groups.push(g);
    }
    let n = index.len();
    let mut data = vec![0u8; n * n];
    let mut phases: BTreeMap<usize, P> = BTreeMap::new();
    for (id, node) in graph.nodes() {
        if let Some(&leg) = legs[&id].first() {
            let root = union.root(leg);
            if !index.contains_key(&root) {
                let value = phases.entry(root).or_insert(P::ZERO);
                *value = value.checked_add(node.phase.unwrap_or(P::ZERO))?;
            }
        }
    }
    let mut pairs = BTreeSet::new();
    for (a, b) in h {
        let (a, b) = (union.root(a), union.root(b));
        if a == b {
            if !index.contains_key(&a) {
                let value = phases.entry(a).or_insert(P::ZERO);
                *value = value.checked_add(P::new(1, 1)?)?;
            }
        } else {
            let pair = if a < b { (a, b) } else { (b, a) };
            if !pairs.insert(pair) {
                pairs.remove(&pair);
            }
        }
    }
    for (a, b) in pairs {
        let (Some(&a), Some(&b)) = (index.get(&a), index.get(&b)) else {
            return Err(Error::InvalidGraphState);
        };
        data[a * n + b] = 1;
        data[b * n + a] = 1;
    }
    for (root, phase) in phases {
        if !index.contains_key(&root) && phase == P::new(1, 1)? {
            return Err(Error::InvalidGraphState);
        }
    }
    Ok(CutState {
        kind: StateKind::CopiedGraph {
            adjacency: BinaryMatrix::new(n, n, data, limits)?,
            groups,
        },
    })
}
