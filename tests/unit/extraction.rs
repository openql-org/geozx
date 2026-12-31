// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::*;
use crate::RationalPhase as P;
#[test]
fn compact_builder_handles_x_phase_exactly() {
    let space = Graph::default().space().clone();
    let p = space.standard_site().unwrap();
    let c = ExtractedCircuit {
        gates: vec![Gate::XPhase {
            qubit: 0,
            phase: P::new(1, 1).unwrap(),
        }],
        scalar: C::ONE,
        factor: crate::GlobalFactor::ONE,
        space,
        sites: vec![p],
        semantics: SemanticVerification::NotRequested,
    };
    assert_eq!(
        crate::evaluate(&c.to_graph().unwrap(), crate::EvaluationLimits::default())
            .unwrap()
            .data(),
        &[C::ZERO, C::ONE, C::ONE, C::ZERO]
    );
}

#[test]
fn compact_builder_all_gate_kinds_match_ordered_gate_composition() {
    let space = Graph::default().space().clone();
    let p = space.standard_site().unwrap();
    let gates = vec![
        Gate::H(0),
        Gate::ZPhase {
            qubit: 1,
            phase: P::new(1, 4).unwrap(),
        },
        Gate::XPhase {
            qubit: 0,
            phase: P::new(1, 2).unwrap(),
        },
        Gate::Cnot {
            control: 0,
            target: 1,
        },
    ];
    let extracted = ExtractedCircuit {
        gates,
        scalar: C::omega(1),
        factor: crate::GlobalFactor::ONE,
        space,
        sites: vec![p; 2],
        semantics: SemanticVerification::NotRequested,
    };
    // Independent gate matrices, rather than a second call to the shared builder.
    let limits = crate::EvaluationLimits::default();
    let identity =
        crate::Matrix::new(1, 1, vec![C::ONE, C::ZERO, C::ZERO, C::ONE], limits).unwrap();
    let h = C::inv_sqrt_two();
    let hadamard =
        crate::Matrix::new(1, 1, vec![h, h, h, h.checked_neg().unwrap()], limits).unwrap();
    let z = crate::Matrix::new(1, 1, vec![C::ONE, C::ZERO, C::ZERO, C::omega(1)], limits).unwrap();
    let a = C::new([1, 0, 1, 0], 1);
    let b = C::new([1, 0, -1, 0], 1);
    let x = crate::Matrix::new(1, 1, vec![a, b, b, a], limits).unwrap();
    let cnot = crate::Matrix::new(
        2,
        2,
        vec![
            C::ONE,
            C::ZERO,
            C::ZERO,
            C::ZERO,
            C::ZERO,
            C::ONE,
            C::ZERO,
            C::ZERO,
            C::ZERO,
            C::ZERO,
            C::ZERO,
            C::ONE,
            C::ZERO,
            C::ZERO,
            C::ONE,
            C::ZERO,
        ],
        limits,
    )
    .unwrap();
    let expected = cnot
        .compose(&x.tensor(&identity, limits).unwrap(), limits)
        .unwrap()
        .compose(&identity.tensor(&z, limits).unwrap(), limits)
        .unwrap()
        .compose(&hadamard.tensor(&identity, limits).unwrap(), limits)
        .unwrap();
    let expected = crate::Matrix::new(
        2,
        2,
        expected
            .data()
            .iter()
            .map(|&value| value.checked_mul(C::omega(1)).unwrap())
            .collect(),
        limits,
    )
    .unwrap();
    assert_eq!(
        crate::evaluate(&extracted.to_graph().unwrap(), limits).unwrap(),
        expected
    );
    let empty = ExtractedCircuit {
        gates: vec![],
        scalar: C::ONE,
        factor: crate::GlobalFactor::ONE,
        space: Graph::default().space().clone(),
        sites: vec![],
        semantics: SemanticVerification::NotRequested,
    };
    empty.to_graph().unwrap();
}
