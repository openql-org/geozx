// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use super::*;
#[test]
fn a_non_phase_gate_cannot_enter_the_internal_phase_block() {
    let mut sink = Sink {
        gates: vec![],
        limit: 10,
    };
    let mut work = Work(100);
    assert_eq!(
        block(1, &[Gate::H(0)], &mut sink, &mut work),
        Err(Error::InvalidProgram)
    );
}

#[test]
fn internal_phase_block_resynthesis_matches_exact_gate_semantics() {
    let t = P::new(1, 4).unwrap();
    let cx = Gate::Cnot {
        control: 0,
        target: 1,
    };
    let reverse = Gate::Cnot {
        control: 1,
        target: 0,
    };
    for gates in [
        vec![cx, reverse, cx],
        vec![reverse],
        vec![cx],
        vec![
            cx,
            Gate::ZPhase { qubit: 1, phase: t },
            Gate::ZPhase { qubit: 1, phase: t },
            cx,
        ],
        vec![],
        vec![Gate::ZPhase {
            qubit: 0,
            phase: P::ZERO,
        }],
    ] {
        let mut sink = Sink {
            gates: vec![],
            limit: 100,
        };
        let mut work = Work(10000);
        block(2, &gates, &mut sink, &mut work).unwrap();
        let before = Program::new(2, gates, ProgramLimits::default()).unwrap();
        let after = Program::new(2, sink.gates, ProgramLimits::default()).unwrap();
        assert_eq!(
            crate::evaluate(
                &before.to_graph().unwrap(),
                crate::EvaluationLimits::default()
            )
            .unwrap(),
            crate::evaluate(
                &after.to_graph().unwrap(),
                crate::EvaluationLimits::default()
            )
            .unwrap()
        );
    }
}

#[test]
fn candidate_gate_limits_are_distinct_from_work_exhaustion() {
    let cx = Gate::Cnot {
        control: 0,
        target: 1,
    };
    let reverse = Gate::Cnot {
        control: 1,
        target: 0,
    };
    let t = Gate::ZPhase {
        qubit: 1,
        phase: P::new(1, 4).unwrap(),
    };
    // Stop in gadget emission, a normal elimination, or a pivot swap respectively.
    for (gates, limit) in [
        (vec![cx, t], 2),
        (vec![cx, t], 3),
        (vec![cx, t, reverse, cx], 4),
    ] {
        let mut sink = Sink {
            gates: vec![],
            limit,
        };
        let mut work = Work(10000);
        assert_eq!(block(2, &gates, &mut sink, &mut work), Ok(None));
        assert!(sink.gates.len() <= limit);
    }
    let mut sink = Sink {
        gates: vec![],
        limit: 100,
    };
    assert_eq!(
        block(2, &[cx], &mut sink, &mut Work(0)),
        Err(Error::ProgramLimit(Some("max_work")))
    );
}
