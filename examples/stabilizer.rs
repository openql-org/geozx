// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Prepare a Bell state, select a measurement outcome, and correct the other qubit.
use geozx::{circuit::Gate, stabilizer::*, *};
fn main() -> Result<()> {
    let mut state = StabilizerState::zero(2, StabilizerLimits::default())?;
    state.apply(Gate::H(0))?;
    state.apply(Gate::Cnot {
        control: 0,
        target: 1,
    })?;
    assert_eq!(
        state.expectation(&[Pauli::Y, Pauli::Y])?,
        PauliExpectation::Negative
    );
    let report = state.postselect_z(0, true)?;
    state.apply_if(
        report.outcome,
        Gate::XPhase {
            qubit: 1,
            phase: RationalPhase::new(1, 1)?,
        },
    )?;
    assert_eq!(
        state.expectation(&[Pauli::I, Pauli::Z])?,
        PauliExpectation::Positive
    );
    println!(
        "Selected outcome {} with probability {:?}; feedforward makes the second bit zero.",
        report.outcome, report.probability
    );
    Ok(())
}
