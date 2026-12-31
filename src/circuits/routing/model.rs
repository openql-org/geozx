// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use crate::{
    program::{Program, ProgramLimits},
    rewrite::{SemanticVerification, Verification},
};

#[derive(Debug, Clone, Copy)]
pub struct RoutingOptions {
    pub limits: ProgramLimits,
    pub max_work: usize,
    pub verification: Verification,
}
impl Default for RoutingOptions {
    fn default() -> Self {
        Self {
            limits: ProgramLimits::default(),
            max_work: 10_000_000,
            verification: Verification::default(),
        }
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RoutingVerificationBasis {
    Unchanged,
    ExactMatrix,
    ExactMatrixWithSharedFactor,
    NotRequested,
}
#[derive(Debug, Clone)]
pub struct RoutingReport {
    pub program: Program,
    pub cnot_before: usize,
    pub cnot_after: usize,
    pub swaps: usize,
    pub direction_reversals: usize,
    pub added_hadamards: usize,
    pub work_consumed: usize,
    pub semantics: SemanticVerification,
    pub verification_basis: RoutingVerificationBasis,
}
