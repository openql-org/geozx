// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Compose a program with its adjoint, and place two copies side by side.
use geozx::{
    circuit::Gate,
    program::{Program, ProgramLimits},
    *,
};
fn main() -> Result<()> {
    let limits = ProgramLimits::default();
    let program = Program::new(
        2,
        vec![
            Gate::H(0),
            Gate::Cnot {
                control: 0,
                target: 1,
            },
            Gate::ZPhase {
                qubit: 1,
                phase: RationalPhase::new(1, 4)?,
            },
        ],
        limits,
    )?;
    let product = program.adjoint(limits)?.compose(&program, limits)?;
    let eval = EvaluationLimits {
        max_edges: 1024,
        ..EvaluationLimits::default()
    };
    let identity = evaluate(&product.to_graph()?, eval)?;
    for r in 0..4 {
        for c in 0..4 {
            assert_eq!(
                identity.get(r, c),
                Some(Cyclotomic8::integer(i128::from(r == c)))
            );
        }
    }
    let pair = program.tensor(&program, limits)?;
    assert_eq!(pair.qubits(), 4);
    println!(
        "U adjoint composed with U is exactly identity; parallel copy has {} wires.",
        pair.qubits()
    );
    Ok(())
}
