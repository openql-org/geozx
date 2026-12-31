// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::*;
use crate::program::ProgramLimits;
#[test]
fn phase_sensitive_verification_rejects_mismatched_candidates() {
    let a = Program::new(1, vec![Gate::H(0)], ProgramLimits::default()).unwrap();
    let b = Program::new(1, vec![], ProgramLimits::default()).unwrap();
    assert_eq!(
        verify(&a, &b, Verification::default()),
        Err(Error::SemanticMismatch)
    );
    let mut c = a.clone();
    c.multiply_scalar(crate::Cyclotomic8::omega(1)).unwrap();
    assert_eq!(
        verify(&a, &c, Verification::default()),
        Err(Error::SemanticMismatch)
    );
}

#[test]
fn verification_reports_the_actual_equality_basis() {
    let a = Program::new(1, vec![Gate::H(0)], ProgramLimits::default()).unwrap();
    let b = Program::new(1, vec![Gate::H(0); 3], ProgramLimits::default()).unwrap();
    assert_eq!(
        verify(&a, &b, Verification::default()).unwrap(),
        (
            SemanticVerification::Exact,
            RoutingVerificationBasis::ExactMatrix
        )
    );
    assert_eq!(
        verify(&a, &a, Verification::default()).unwrap(),
        (
            SemanticVerification::Exact,
            RoutingVerificationBasis::Unchanged
        )
    );
    assert_eq!(
        verify(&a, &b, Verification::NotRequested).unwrap(),
        (
            SemanticVerification::NotRequested,
            RoutingVerificationBasis::NotRequested
        )
    );
}

#[test]
fn native_emission_rejects_absent_couplings_before_emitting_anything() {
    let options = RoutingOptions::default();
    let mut builder = Builder {
        gates: vec![],
        remaining: options.max_work,
        options,
        swaps: 0,
        direction_reversals: 0,
    };
    let map = CouplingMap::new_directed(2, &[], super::super::CouplingLimits::default()).unwrap();
    assert_eq!(builder.cnot(&map, 0, 1), Err(Error::NoRoute));
    assert!(builder.gates.is_empty());
    assert_eq!(builder.direction_reversals, 0);
    let native =
        CouplingMap::new_directed(2, &[(1, 0)], super::super::CouplingLimits::default()).unwrap();
    builder.cnot(&native, 0, 1).unwrap();
    builder.cnot(&native, 1, 0).unwrap();
    assert_eq!(builder.direction_reversals, 1);
    let emitted = Program::new(2, builder.gates, ProgramLimits::default()).unwrap();
    let source = Program::new(
        2,
        vec![
            Gate::Cnot {
                control: 0,
                target: 1,
            },
            Gate::Cnot {
                control: 1,
                target: 0,
            },
        ],
        ProgramLimits::default(),
    )
    .unwrap();
    assert_eq!(
        verify(&source, &emitted, Verification::default())
            .unwrap()
            .0,
        SemanticVerification::Exact
    );
}

#[test]
fn different_global_factors_are_never_cancelled_as_if_equal() {
    let a = Program::new(1, vec![Gate::H(0)], ProgramLimits::default()).unwrap();
    let mut b = a.clone();
    b.multiply_factor(crate::GlobalFactor {
        sqrt2_power: 0,
        phase: crate::RationalPhase::new(1, 2).unwrap(),
    })
    .unwrap();
    assert_eq!(
        verify(&a, &b, Verification::default()),
        Err(Error::SemanticMismatch)
    );
    let mut phased = a.clone();
    phased
        .multiply_factor(crate::GlobalFactor {
            sqrt2_power: 0,
            phase: crate::RationalPhase::new(1, 3).unwrap(),
        })
        .unwrap();
    let pair = phased
        .compose(
            &Program::new(1, vec![Gate::H(0); 2], ProgramLimits::default()).unwrap(),
            ProgramLimits::default(),
        )
        .unwrap();
    assert_eq!(
        verify(&phased, &pair, Verification::default()).unwrap().1,
        RoutingVerificationBasis::ExactMatrixWithSharedFactor
    );
}
