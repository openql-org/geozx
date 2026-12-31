// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use crate::{
    Cyclotomic8, NodeId, RationalPhase,
    graphlike::GraphLike,
    rewrite::{SemanticVerification, StopReason, Verification},
};

#[derive(Debug, Clone, Copy)]
pub struct GraphGadgetOptions {
    pub max_vertices: usize,
    pub max_edges: usize,
    pub max_steps: usize,
    pub max_work: usize,
    pub verification: Verification,
}
impl Default for GraphGadgetOptions {
    fn default() -> Self {
        Self {
            max_vertices: 256,
            max_edges: 4096,
            max_steps: 10000,
            max_work: 10_000_000,
            verification: Verification::default(),
        }
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GraphGadgetStep {
    pub support: Vec<NodeId>,
    pub removed: Vec<NodeId>,
    pub retained_leaf: Option<NodeId>,
    pub phases_before: [RationalPhase; 2],
    pub phase_after: RationalPhase,
    pub scalar_before: Cyclotomic8,
    pub scalar_after: Cyclotomic8,
    pub factor_before: crate::GlobalFactor,
    pub factor_after: crate::GlobalFactor,
}
#[derive(Debug, Clone)]
pub struct GraphGadgetReport {
    pub graph: GraphLike,
    pub steps: Vec<GraphGadgetStep>,
    pub stop: StopReason,
    pub work_consumed: usize,
    pub semantics: SemanticVerification,
}
