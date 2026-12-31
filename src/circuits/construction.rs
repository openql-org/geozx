// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Shared private mutation records, independent of circuit/diagram planning algorithms.
use crate::graph::{Edge, Node};
use crate::{EdgeId, GlobalFactor, NodeId, NodeKind, Port, RationalPhase as P, SiteId};
use std::collections::{BTreeMap, BTreeSet};
/// A validated local gate plan, shared by all circuit-to-graph construction.
pub(crate) struct GatePlan {
    pub nodes: Vec<(usize, NodeKind, Option<P>, SiteId)>,
    pub connect: bool,
    pub factor: GlobalFactor,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Wire {
    pub site: SiteId,
    pub output: NodeId,
    pub port: Port,
}
pub(crate) struct Patch {
    pub next_node: u64,
    pub next_edge: u64,
    pub nodes: Vec<(NodeId, Node)>,
    pub edges: Vec<(EdgeId, Edge)>,
    pub node_edits: BTreeMap<NodeId, Node>,
    pub edge_edits: BTreeMap<EdgeId, Edge>,
    pub wires: BTreeMap<usize, Wire>,
    pub removed: BTreeSet<usize>,
    pub next_qubit: usize,
}
