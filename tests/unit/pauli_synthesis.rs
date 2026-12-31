// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::*;
#[test]
fn only_global_scalars_have_a_ratio() {
    let program = |gates| Program::new(1, gates, ProgramLimits::default()).unwrap();
    let z = |phase| Gate::ZPhase { qubit: 0, phase };
    let x = |phase| Gate::XPhase { qubit: 0, phase };
    // ZX = -XZ.
    let first = program(vec![x(P::ONE), z(P::ONE)]);
    let second = program(vec![z(P::ONE), x(P::ONE)]);
    let (scalar, factor) = ratio(&first, &second).unwrap();
    assert_eq!(factor.apply_to_cyclotomic8(scalar), Ok(C::integer(-1)));
    assert_eq!(ratio(&first, &first), Ok((C::ONE, GlobalFactor::ONE)));
    let other = ratio(&first, &program(vec![]));
    assert_eq!(other, Err(Error::SemanticMismatch));
}
