// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

use crate::{
    Cyclotomic8, EuclideanSpace, GlobalFactor, NodeId, RationalPhase, SiteId,
    diagram::DiagramLimits,
    pauli::Pauli,
    pauli_flow::{PauliFlowCertificate, PauliFlowLimits},
    rewrite::{SemanticVerification, Verification},
};
use std::collections::BTreeMap;
#[derive(Debug, Clone, Copy)]
pub struct PatternOptions {
    pub flow: PauliFlowLimits,
    pub max_operations: usize,
    pub max_work: usize,
    pub diagram_limits: DiagramLimits,
    pub verification: Verification,
}
impl Default for PatternOptions {
    fn default() -> Self {
        Self {
            flow: PauliFlowLimits::default(),
            max_operations: 20000,
            max_work: 20_000_000,
            diagram_limits: DiagramLimits::default(),
            verification: Verification::default(),
        }
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConditionalPauli {
    pub qubit: usize,
    pub axis: Pauli,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MeasurementStep {
    pub vertex: NodeId,
    pub qubit: usize,
    /// Bra angle theta: <+_theta|, theta in multiples of pi.
    pub angle: RationalPhase,
    pub corrections: Vec<ConditionalPauli>,
    /// Exact additional global phase when the measured outcome is one.
    pub phase_correction: RationalPhase,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PatternCommand {
    PreparePlus { qubit: usize, site: SiteId },
    Cz { a: usize, b: usize },
    Measure { step: usize },
    ZPhase { qubit: usize, phase: RationalPhase },
    Swap { a: usize, b: usize },
}
/// Immutable extraction result. Branch outcomes are in measurements() order.
#[derive(Debug, Clone)]
pub struct MeasurementPattern {
    pub(super) space: EuclideanSpace,
    pub(super) input_sites: Vec<SiteId>,
    pub(super) inputs: Vec<NodeId>,
    pub(super) outputs: Vec<NodeId>,
    pub(super) resources: BTreeMap<NodeId, usize>,
    pub(super) commands: Vec<PatternCommand>,
    pub(super) measurements: Vec<MeasurementStep>,
    pub(super) flow: PauliFlowCertificate,
    pub(super) factor: GlobalFactor,
    pub(super) scalar: Cyclotomic8,
    pub(super) max_operations: usize,
    pub(super) semantics: SemanticVerification,
}
impl MeasurementPattern {
    pub fn semantics(&self) -> SemanticVerification {
        self.semantics
    }
    pub fn inputs(&self) -> &[NodeId] {
        &self.inputs
    }
    pub fn outputs(&self) -> &[NodeId] {
        &self.outputs
    }
    /// Initial resource-wire assignment, before the final output permutation.
    pub fn resource_qubit(&self, node: NodeId) -> Option<usize> {
        self.resources.get(&node).copied()
    }
    pub fn commands(&self) -> &[PatternCommand] {
        &self.commands
    }
    pub fn measurements(&self) -> &[MeasurementStep] {
        &self.measurements
    }
    pub fn flow(&self) -> &PauliFlowCertificate {
        &self.flow
    }
    pub fn normalization(&self) -> GlobalFactor {
        self.factor
    }
    pub fn scalar(&self) -> Cyclotomic8 {
        self.scalar
    }
}
