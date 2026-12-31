// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::*;
use crate::{circuit::Gate, cli::options, program::ProgramLimits};
#[test]
fn proofs_fall_back_to_matrices_and_reject_different_programs() {
    let options = options::parse(&["optimize".into()]).unwrap();
    let limits = EvaluationLimits::default();
    let program = |gates| Program::new(1, gates, ProgramLimits::default()).unwrap();
    // A scalar three is no power of sqrt(2) times a phase, so diagrams do not decide.
    let mut scaled = program(vec![Gate::H(0)]);
    scaled.multiply_scalar(Cyclotomic8::integer(3)).unwrap();
    let proof = prove(&scaled, &scaled, &options, limits);
    assert_eq!(proof, Ok("CompleteMatrix"));
    let result = prove(
        &program(vec![Gate::H(0)]),
        &program(vec![]),
        &options,
        limits,
    );
    assert_eq!(result, Err(Error::SemanticMismatch));
    // Without a proof request, nothing is compared.
    let hadamard = program(vec![Gate::H(0)]);
    assert_eq!(
        prove(&hadamard, &hadamard, &options, limits),
        Ok("DiagramReduction")
    );
    let skipped = options::parse(&["optimize".into(), "--no-verify".into()]).unwrap();
    let proof = prove(&hadamard, &program(vec![]), &skipped, limits);
    assert_eq!(proof, Ok("NotRequested"));
}
