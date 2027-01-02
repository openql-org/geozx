// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
#[path = "common/random.rs"]
mod random;
use geozx::{circuit::Gate, phase_gadget::*, program::*, rewrite::Verification, *};
use random::Random;
#[test]
fn gadget_matrices_match_the_parity_definition_including_global_scalar() {
    for mask in 1usize..8 {
        for phase in 0..8 {
            let p = RationalPhase::new(phase, 4).unwrap();
            let support = (0..3).filter(|q| mask & (1 << q) != 0).collect();
            let gadget = PhaseGadget::new(support, p, 3).unwrap();
            assert_eq!(gadget.phase(), p);
            assert!(!gadget.qubits().is_empty());
            let program =
                Program::new(3, gadget.gates(16).unwrap(), ProgramLimits::default()).unwrap();
            let m = evaluate(&program.to_graph().unwrap(), EvaluationLimits::default()).unwrap();
            for column in 0..8 {
                let parity = gadget
                    .qubits()
                    .iter()
                    .fold(0, |parity, &q| parity ^ ((column >> (2 - q)) & 1));
                for row in 0..8 {
                    assert_eq!(
                        m.get(row, column),
                        Some(if row != column {
                            Cyclotomic8::ZERO
                        } else if parity == 1 {
                            Cyclotomic8::from_phase(p).unwrap()
                        } else {
                            Cyclotomic8::ONE
                        })
                    );
                }
            }
        }
    }
}
#[test]
fn optimization_reduces_t_count_across_repeated_parities() {
    let t = RationalPhase::new(1, 4).unwrap();
    let program = Program::new(
        2,
        vec![
            Gate::Cnot {
                control: 0,
                target: 1,
            },
            Gate::ZPhase { qubit: 1, phase: t },
            Gate::ZPhase { qubit: 1, phase: t },
            Gate::Cnot {
                control: 0,
                target: 1,
            },
        ],
        ProgramLimits::default(),
    )
    .unwrap();
    let report = optimize_phase_blocks(&program, PhaseOptimizationOptions::default()).unwrap();
    assert_eq!(report.t_count_before, Some(2));
    assert_eq!(report.t_count_after, Some(0));
    assert_eq!(report.merged_phases, 1);
    assert_eq!(report.blocks, 1);
    assert_eq!(
        evaluate(&program.to_graph().unwrap(), EvaluationLimits::default()).unwrap(),
        evaluate(
            &report.program.to_graph().unwrap(),
            EvaluationLimits::default()
        )
        .unwrap()
    );
}
#[test]
fn random_phase_blocks_match_an_independent_basis_permutation_and_phase_oracle() {
    for seed in 0..32u64 {
        let mut random = Random(seed);
        let mut gates = vec![];
        for _ in 0..12 {
            let q = random.below(3);
            gates.push(if random.below(2) == 0 {
                Gate::Cnot {
                    control: q,
                    target: (q + 1) % 3,
                }
            } else {
                Gate::ZPhase {
                    qubit: q,
                    phase: RationalPhase::new(random.below(8) as i128, 4).unwrap(),
                }
            });
        }
        let program = Program::new(3, gates, ProgramLimits::default()).unwrap();
        let report = optimize_phase_blocks(
            &program,
            PhaseOptimizationOptions {
                policy: PhaseOptimizationPolicy::Always,
                ..PhaseOptimizationOptions::default()
            },
        )
        .unwrap();
        let m = evaluate(
            &report.program.to_graph().unwrap(),
            EvaluationLimits::default(),
        )
        .unwrap();
        for input in 0..8 {
            let mut bits = input;
            let mut phase = RationalPhase::ZERO;
            for &gate in program.gates() {
                match gate {
                    Gate::Cnot { control, target } => {
                        if bits & (1 << (2 - control)) != 0 {
                            bits ^= 1 << (2 - target);
                        }
                    }
                    Gate::ZPhase { qubit, phase: p } => {
                        if bits & (1 << (2 - qubit)) != 0 {
                            phase = phase.checked_add(p).unwrap();
                        }
                    }
                    _ => unreachable!(),
                }
            }
            for output in 0..8 {
                assert_eq!(
                    m.get(output, input),
                    Some(if output == bits {
                        Cyclotomic8::from_phase(phase).unwrap()
                    } else {
                        Cyclotomic8::ZERO
                    })
                );
            }
        }
        assert!(report.t_count_after.unwrap() <= report.t_count_before.unwrap());
    }
}
#[test]
fn barriers_scalars_general_phases_and_empty_programs_are_preserved() {
    let t = RationalPhase::new(1, 4).unwrap();
    let mut program = Program::new(
        2,
        vec![
            Gate::H(0),
            Gate::ZPhase { qubit: 0, phase: t },
            Gate::XPhase { qubit: 1, phase: t },
            Gate::ZPhase { qubit: 0, phase: t },
        ],
        ProgramLimits::default(),
    )
    .unwrap();
    program.multiply_scalar(Cyclotomic8::omega(1)).unwrap();
    let report = optimize_phase_blocks(&program, PhaseOptimizationOptions::default()).unwrap();
    assert_eq!(report.blocks, 2);
    assert_eq!(report.program.scalar(), program.scalar());
    assert_eq!(report.t_count_before, Some(3));
    let general = Program::new(
        1,
        vec![Gate::ZPhase {
            qubit: 0,
            phase: RationalPhase::new(1, 3).unwrap(),
        }],
        ProgramLimits::default(),
    )
    .unwrap();
    assert_eq!(general.t_count(), None);
    assert_eq!(
        optimize_phase_blocks(&general, PhaseOptimizationOptions::default())
            .unwrap()
            .verification_basis,
        PhaseVerificationBasis::Unchanged
    );
    let report = optimize_phase_blocks(
        &general,
        PhaseOptimizationOptions {
            verification: Verification::NotRequested,
            ..PhaseOptimizationOptions::default()
        },
    )
    .unwrap();
    assert_eq!(report.t_count_after, None);
    let empty = Program::new(0, vec![], ProgramLimits::default()).unwrap();
    assert!(
        optimize_phase_blocks(&empty, PhaseOptimizationOptions::default())
            .unwrap()
            .program
            .gates()
            .is_empty()
    );
}
#[test]
fn gadget_program_and_optimizer_limits_and_overflow_are_typed() {
    for support in [vec![], vec![0, 0], vec![2]] {
        assert_eq!(
            PhaseGadget::new(support, RationalPhase::ZERO, 2),
            Err(Error::InvalidPhaseGadget)
        );
    }
    let g = PhaseGadget::new(vec![1, 0], RationalPhase::new(1, 4).unwrap(), 2).unwrap();
    assert_eq!(g.gates(2), Err(Error::ProgramLimit(Some("max_gates"))));
    assert_eq!(g.gates(3).unwrap().len(), 3);
    assert!(
        PhaseGadget::new(vec![0], RationalPhase::ZERO, 1)
            .unwrap()
            .gates(0)
            .unwrap()
            .is_empty()
    );
    assert_eq!(
        Program::new(1, vec![Gate::H(1)], ProgramLimits::default()),
        Err(Error::InvalidQubit)
    );
    assert_eq!(
        Program::new(
            1,
            vec![],
            ProgramLimits {
                max_qubits: 0,
                max_gates: 0
            }
        ),
        Err(Error::ProgramLimit(Some("max_qubits")))
    );
    let p = Program::new(
        1,
        vec![Gate::ZPhase {
            qubit: 0,
            phase: RationalPhase::new(1, 4).unwrap(),
        }],
        ProgramLimits::default(),
    )
    .unwrap();
    for (options, name) in [
        (
            PhaseOptimizationOptions {
                max_work: 0,
                ..PhaseOptimizationOptions::default()
            },
            "max_work",
        ),
        (
            PhaseOptimizationOptions {
                limits: ProgramLimits {
                    max_qubits: 0,
                    max_gates: 1,
                },
                ..PhaseOptimizationOptions::default()
            },
            "max_qubits",
        ),
        (
            PhaseOptimizationOptions {
                limits: ProgramLimits {
                    max_qubits: 1,
                    max_gates: 0,
                },
                ..PhaseOptimizationOptions::default()
            },
            "max_gates",
        ),
    ] {
        assert!(matches!(
            optimize_phase_blocks(&p, options),
            Err(Error::ProgramLimit(Some(n))) if n == name
        ));
    }
    let d = i128::MAX / 2;
    let p = Program::new(
        1,
        vec![
            Gate::ZPhase {
                qubit: 0,
                phase: RationalPhase::new(1, d).unwrap(),
            },
            Gate::ZPhase {
                qubit: 0,
                phase: RationalPhase::new(1, d - 1).unwrap(),
            },
        ],
        ProgramLimits::default(),
    )
    .unwrap();
    let before = p.clone();
    assert!(matches!(
        optimize_phase_blocks(
            &p,
            PhaseOptimizationOptions {
                verification: Verification::NotRequested,
                ..PhaseOptimizationOptions::default()
            }
        ),
        Err(Error::ArithmeticOverflow)
    ));
    assert_eq!(p, before);
    let mut p = Program::new(0, vec![], ProgramLimits::default()).unwrap();
    p.multiply_scalar(Cyclotomic8::integer(i128::MAX)).unwrap();
    let before = p.clone();
    assert_eq!(
        p.multiply_scalar(Cyclotomic8::integer(3)),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(p, before);
}

#[test]
fn long_symbolic_blocks_can_be_optimized_without_materializing_a_dense_graph() {
    let gates = vec![
        Gate::Cnot {
            control: 0,
            target: 1
        };
        1000
    ];
    let p = Program::new(2, gates, ProgramLimits::default()).unwrap();
    let report = optimize_phase_blocks(
        &p,
        PhaseOptimizationOptions {
            verification: Verification::NotRequested,
            ..PhaseOptimizationOptions::default()
        },
    )
    .unwrap();
    assert!(report.program.gates().is_empty());
    assert_eq!(report.program.t_count(), Some(0));
}

#[test]
fn cost_policy_preserves_the_input_when_resynthesis_increases_cnot_count() {
    let t = RationalPhase::new(1, 4).unwrap();
    let mut gates: Vec<_> = (0..63)
        .map(|control| Gate::Cnot {
            control,
            target: control + 1,
        })
        .collect();
    gates.extend((0..64).map(|qubit| Gate::ZPhase { qubit, phase: t }));
    let program = Program::new(64, gates, ProgramLimits::default()).unwrap();
    for policy in [
        PhaseOptimizationPolicy::NonIncreasingCnot,
        PhaseOptimizationPolicy::TCountThenCnot,
        PhaseOptimizationPolicy::Always,
    ] {
        let report = optimize_phase_blocks(
            &program,
            PhaseOptimizationOptions {
                policy,
                verification: Verification::NotRequested,
                ..PhaseOptimizationOptions::default()
            },
        )
        .unwrap();
        assert_eq!(report.cnot_count_before, 63);
        assert_eq!(report.candidate_cnot_count, Some(6048));
        assert_eq!(report.candidate_t_count, Some(64));
        if policy == PhaseOptimizationPolicy::Always {
            assert_eq!(report.cnot_count_after, 6048);
            assert_eq!(report.decision, PhaseOptimizationDecision::Applied);
            // Independent sparse basis action avoids a 2^64-sized matrix.
            let action = |p: &Program, mut bits: u64| {
                let mut phase = RationalPhase::ZERO;
                for &gate in p.gates() {
                    match gate {
                        Gate::Cnot { control, target } => {
                            if bits & (1 << (63 - control)) != 0 {
                                bits ^= 1 << (63 - target)
                            }
                        }
                        Gate::ZPhase { qubit, phase: p } => {
                            if bits & (1 << (63 - qubit)) != 0 {
                                phase = phase.checked_add(p).unwrap()
                            }
                        }
                        _ => unreachable!(),
                    }
                }
                (bits, phase)
            };
            for input in (0..64)
                .map(|q| 1u64 << q)
                .chain([0, u64::MAX, 0xabcdef0123456789])
            {
                assert_eq!(action(&program, input), action(&report.program, input));
            }
        } else {
            assert_eq!(report.program, program);
            assert_eq!(report.cnot_count_after, 63);
            assert_eq!(report.decision, PhaseOptimizationDecision::KeptOriginal);
        }
    }
}
#[test]
fn t_priority_is_explicit_and_unknown_t_cost_uses_known_gate_counts() {
    let program = Program::new(
        2,
        vec![
            Gate::Cnot {
                control: 0,
                target: 1,
            },
            Gate::ZPhase {
                qubit: 1,
                phase: RationalPhase::new(1, 4).unwrap(),
            },
            Gate::ZPhase {
                qubit: 1,
                phase: RationalPhase::new(1, 4).unwrap(),
            },
        ],
        ProgramLimits::default(),
    )
    .unwrap();
    let kept = optimize_phase_blocks(&program, PhaseOptimizationOptions::default()).unwrap();
    assert_eq!(kept.program, program);
    assert_eq!(kept.candidate_cnot_count, Some(3));
    let accepted = optimize_phase_blocks(
        &program,
        PhaseOptimizationOptions {
            policy: PhaseOptimizationPolicy::TCountThenCnot,
            ..PhaseOptimizationOptions::default()
        },
    )
    .unwrap();
    assert_eq!(accepted.t_count_after, Some(0));
    assert_eq!(accepted.cnot_count_after, 3);
    assert_eq!(accepted.decision, PhaseOptimizationDecision::Applied);
    let general = Program::new(
        1,
        vec![
            Gate::ZPhase {
                qubit: 0,
                phase: RationalPhase::new(1, 3).unwrap()
            };
            2
        ],
        ProgramLimits::default(),
    )
    .unwrap();
    let report = optimize_phase_blocks(
        &general,
        PhaseOptimizationOptions {
            policy: PhaseOptimizationPolicy::TCountThenCnot,
            verification: Verification::NotRequested,
            ..PhaseOptimizationOptions::default()
        },
    )
    .unwrap();
    assert_eq!(report.t_count_after, None);
    assert_eq!(report.program.gates().len(), 1);
}
#[test]
fn program_diagrams_preserve_large_normalization_and_explicit_scalars() {
    use geozx::diagram::DiagramLimits;
    let mut program = Program::new(
        2,
        vec![
            Gate::Cnot {
                control: 0,
                target: 1
            };
            10000
        ],
        ProgramLimits::default(),
    )
    .unwrap();
    program.multiply_scalar(Cyclotomic8::omega(3)).unwrap();
    let diagram = program.to_diagram(DiagramLimits::default()).unwrap();
    assert_eq!(diagram.factor().sqrt2_power, 10000);
    assert_eq!(diagram.unscaled_graph().scalar(), program.scalar());
    diagram.unscaled_graph().validate().unwrap();
    assert!(matches!(
        program.to_diagram(DiagramLimits { max_vertices: 4 }),
        Err(Error::ConstructionLimit(Some("max_vertices")))
    ));
    let small = Program::new(
        2,
        vec![
            Gate::Cnot {
                control: 0,
                target: 1
            };
            254
        ],
        ProgramLimits::default(),
    )
    .unwrap();
    assert_eq!(small.to_graph(), Err(Error::ArithmeticOverflow));
    assert!(small.to_diagram(DiagramLimits::default()).is_ok());
}

#[test]
fn decisions_are_independent_across_phase_blocks() {
    let cx = Gate::Cnot {
        control: 0,
        target: 1,
    };
    let t = Gate::ZPhase {
        qubit: 1,
        phase: RationalPhase::new(1, 4).unwrap(),
    };
    // The first block reduces T2 to S without extra CNOTs. The second grows CNOTs.
    for reverse in [false, true] {
        let (good, bad) = (vec![cx, t, t, cx], vec![cx, t]);
        let mut gates = if reverse { bad.clone() } else { good.clone() };
        gates.push(Gate::H(0));
        gates.extend(if reverse { good } else { bad });
        let program = Program::new(2, gates, ProgramLimits::default()).unwrap();
        let report = optimize_phase_blocks(&program, PhaseOptimizationOptions::default()).unwrap();
        assert_eq!(report.t_count_after, Some(1));
        assert_eq!(report.cnot_count_after, 3);
        assert_eq!(report.merged_phases, 1);
        assert_eq!(
            report.verification_basis,
            PhaseVerificationBasis::ExactMatrix
        );
        assert_eq!(report.candidate_cnot_count, Some(5));
        assert_eq!(report.candidate_t_count, Some(1));
        assert_eq!(report.block_reports.len(), 2);
        let good_index = usize::from(reverse);
        assert_eq!(
            report.block_reports[good_index].decision,
            PhaseBlockDecision::Applied
        );
        assert_eq!(
            report.block_reports[1 - good_index].decision,
            PhaseBlockDecision::KeptOriginal
        );
        assert_eq!(report.block_reports[good_index].t_count_before, Some(2));
        assert_eq!(report.block_reports[good_index].t_count_after, Some(0));
        assert_eq!(report.block_reports[good_index].cnot_count_before, 2);
        assert_eq!(report.block_reports[good_index].cnot_count_after, 2);
        assert_eq!(
            report.block_reports[good_index].candidate_gate_count,
            Some(3)
        );
        assert_eq!(
            report.block_reports[good_index].input_range,
            if reverse { 3..7 } else { 0..4 }
        );
        assert_ne!(report.program, program);
        assert_eq!(
            evaluate(&program.to_graph().unwrap(), EvaluationLimits::default()).unwrap(),
            evaluate(
                &report.program.to_graph().unwrap(),
                EvaluationLimits::default()
            )
            .unwrap()
        );
    }
}
#[test]
fn oversized_candidates_keep_the_original_block_and_do_not_consume_the_suffix_budget() {
    let cx = Gate::Cnot {
        control: 0,
        target: 1,
    };
    let t = Gate::ZPhase {
        qubit: 1,
        phase: RationalPhase::new(1, 4).unwrap(),
    };
    for policy in [
        PhaseOptimizationPolicy::NonIncreasingCnot,
        PhaseOptimizationPolicy::Always,
        PhaseOptimizationPolicy::TCountThenCnot,
    ] {
        let gates = vec![cx, t, Gate::H(0), t, t];
        let program = Program::new(2, gates, ProgramLimits::default()).unwrap();
        let report = optimize_phase_blocks(
            &program,
            PhaseOptimizationOptions {
                policy,
                limits: ProgramLimits {
                    max_qubits: 2,
                    max_gates: 5,
                },
                ..PhaseOptimizationOptions::default()
            },
        )
        .unwrap();
        assert_eq!(
            report.program.gates(),
            &[
                cx,
                t,
                Gate::H(0),
                Gate::ZPhase {
                    qubit: 1,
                    phase: RationalPhase::new(1, 2).unwrap()
                }
            ]
        );
        assert_eq!(report.merged_phases, 1);
        assert_eq!(
            report.block_reports[0].decision,
            PhaseBlockDecision::CandidateGateLimit
        );
        assert_eq!(report.block_reports[0].input_range, 0..2);
        assert_eq!(report.block_reports[0].candidate_gate_count, None);
        assert_eq!(report.block_reports[0].candidate_cnot_count, None);
        assert_eq!(report.block_reports[0].candidate_t_count, None);
        assert_eq!(report.candidate_cnot_count, None);
        assert_eq!(report.candidate_t_count, None);
        assert_eq!(
            report.block_reports[1].decision,
            PhaseBlockDecision::Applied
        );
    }
}
#[test]
fn unchanged_programs_need_no_tensor_evaluation() {
    for program in [
        Program::new(8, vec![Gate::H(0)], ProgramLimits::default()).unwrap(),
        Program::new(
            8,
            vec![
                Gate::Cnot {
                    control: 0,
                    target: 1,
                },
                Gate::ZPhase {
                    qubit: 1,
                    phase: RationalPhase::new(1, 4).unwrap(),
                },
            ],
            ProgramLimits::default(),
        )
        .unwrap(),
        Program::new(
            1,
            vec![Gate::ZPhase {
                qubit: 0,
                phase: RationalPhase::new(1, 3).unwrap(),
            }],
            ProgramLimits::default(),
        )
        .unwrap(),
    ] {
        let report = optimize_phase_blocks(&program, PhaseOptimizationOptions::default()).unwrap();
        assert_eq!(report.program, program);
        assert_eq!(report.decision, PhaseOptimizationDecision::KeptOriginal);
        assert_eq!(report.verification_basis, PhaseVerificationBasis::Unchanged);
        assert_eq!(
            report.semantics,
            geozx::rewrite::SemanticVerification::Exact
        );
    }
}

#[test]
fn unchanged_oversized_candidates_skip_evaluation_but_real_changes_do_not() {
    let cx = Gate::Cnot {
        control: 0,
        target: 1,
    };
    let t = Gate::ZPhase {
        qubit: 1,
        phase: RationalPhase::new(1, 4).unwrap(),
    };
    let program = Program::new(8, vec![cx, t], ProgramLimits::default()).unwrap();
    let options = PhaseOptimizationOptions {
        limits: ProgramLimits {
            max_qubits: 8,
            max_gates: 2,
        },
        ..PhaseOptimizationOptions::default()
    };
    let report = optimize_phase_blocks(&program, options).unwrap();
    assert_eq!(report.program, program);
    assert_eq!(report.verification_basis, PhaseVerificationBasis::Unchanged);
    assert_eq!(
        report.block_reports[0].decision,
        PhaseBlockDecision::CandidateGateLimit
    );
    assert!(matches!(
        optimize_phase_blocks(
            &program,
            PhaseOptimizationOptions {
                max_work: 0,
                ..options
            }
        ),
        Err(Error::ProgramLimit(Some("max_work")))
    ));
    let changed = Program::new(8, vec![t, t], ProgramLimits::default()).unwrap();
    assert!(matches!(
        optimize_phase_blocks(&changed, PhaseOptimizationOptions::default()),
        Err(Error::EvaluationLimit(Some("max_entries")))
    ));
    let general = Program::new(
        1,
        vec![
            Gate::ZPhase {
                qubit: 0,
                phase: RationalPhase::new(1, 3).unwrap()
            };
            2
        ],
        ProgramLimits::default(),
    )
    .unwrap();
    assert!(matches!(
        optimize_phase_blocks(&general, PhaseOptimizationOptions::default()),
        Err(Error::UnsupportedPhase)
    ));
    let report = optimize_phase_blocks(
        &general,
        PhaseOptimizationOptions {
            verification: Verification::NotRequested,
            ..PhaseOptimizationOptions::default()
        },
    )
    .unwrap();
    assert_eq!(
        report.verification_basis,
        PhaseVerificationBasis::NotRequested
    );
    assert_eq!(
        report.semantics,
        geozx::rewrite::SemanticVerification::NotRequested
    );
}
