// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::*;
#[test]
fn corrupted_tableaux_do_not_invent_a_deterministic_result() {
    let mut state = StabilizerState::zero(1, StabilizerLimits::default()).unwrap();
    assert_eq!(
        state.expectation(&[Pauli::I]).unwrap(),
        PauliExpectation::Positive
    );
    assert_eq!(
        state.expectation(&[Pauli::Z]).unwrap(),
        PauliExpectation::Positive
    );
    state.apply_pauli(0, Pauli::X).unwrap();
    assert_eq!(
        state.expectation(&[Pauli::Z]).unwrap(),
        PauliExpectation::Negative
    );
    state.apply(Gate::H(0)).unwrap();
    assert_eq!(
        state.expectation(&[Pauli::Z]).unwrap(),
        PauliExpectation::Zero
    );
    state = StabilizerState::zero(1, StabilizerLimits::default()).unwrap();
    state.rows[1].phase = 1;
    assert_eq!(
        state.expectation(&[Pauli::Z]),
        Err(Error::InvalidStabilizerState)
    );
    state.rows[1].phase = 0;
    state.rows[1].z[0] = false;
    assert_eq!(
        state.expectation(&[Pauli::Z]),
        Err(Error::InvalidStabilizerState)
    );
}
