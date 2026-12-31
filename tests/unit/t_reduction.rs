// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::*;
use crate::RationalPhase;
#[test]
fn verification_rejects_a_different_map_and_a_different_phase() {
    let cnot = Gate::Cnot {
        control: 0,
        target: 1,
    };
    let phase = |n| Gate::ZPhase {
        qubit: 1,
        phase: RationalPhase::new(n, 4).unwrap(),
    };
    let block = [cnot, phase(1)];
    assert_eq!(verify(&block, &block, 2), Ok(()));
    for other in [&[phase(1)][..], &[cnot, phase(3)], &[phase(1), cnot]] {
        assert_eq!(verify(&block, other, 2), Err(Error::SemanticMismatch));
    }
    // Only diagonal blocks have a phase polynomial.
    let h = [Gate::H(0)];
    assert_eq!(verify(&block, &h, 2), Err(Error::InvalidProgram));
    let mut budget = Budget(1000);
    let (same, complete) = rebuild(&block, &mut budget, true).unwrap();
    assert!(complete);
    assert_eq!(verify(&block, &same, 2), Ok(()));
    assert_eq!(rebuild(&h, &mut budget, true), Err(Error::InvalidProgram));
}
