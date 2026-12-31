// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::*;
#[test]
fn invalid_phase_operands_never_change_the_multiplier() {
    let mut sink = Sink {
        program: Program::new(0, vec![], ProgramLimits::default()).unwrap(),
        limits: ProgramLimits::default(),
        clean: None,
    };
    let before = sink.program.clone();
    assert_eq!(
        sink.phase_factor(0, RationalAngle::ZERO),
        Err(Error::InvalidQubit)
    );
    assert_eq!(sink.program, before);
    sink.program = Program::new(1, vec![], ProgramLimits::default()).unwrap();
    sink.phase_factor(0, RationalAngle::new(1, 3).unwrap())
        .unwrap();
    assert_eq!(
        sink.program.factor().phase,
        crate::RationalPhase::new(1, 3).unwrap()
    );
}
