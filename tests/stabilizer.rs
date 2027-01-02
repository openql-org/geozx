// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
#[path = "common/random.rs"]
mod random;
use geozx::{circuit::Gate, program::*, stabilizer::*, *};
use random::Random;
fn axes(mut code: usize, n: usize) -> Vec<Pauli> {
    (0..n)
        .map(|_| {
            let p = [Pauli::I, Pauli::X, Pauli::Y, Pauli::Z][code % 4];
            code /= 4;
            p
        })
        .collect()
}
// Independent computational-basis action, including Y|0>=i|1>, Y|1>=-i|0>.
fn pauli_action(state: &[Cyclotomic8], axes: &[Pauli]) -> Vec<Cyclotomic8> {
    let mut result = vec![Cyclotomic8::ZERO; state.len()];
    for (column, &amplitude) in state.iter().enumerate() {
        let mut row = column;
        let mut phase = Cyclotomic8::ONE;
        for (q, &axis) in axes.iter().enumerate() {
            let bit = 1 << (axes.len() - 1 - q);
            let one = column & bit != 0;
            match axis {
                Pauli::I => {}
                Pauli::X => row ^= bit,
                Pauli::Y => {
                    row ^= bit;
                    phase = phase
                        .checked_mul(Cyclotomic8::omega(if one { 6 } else { 2 }))
                        .unwrap();
                }
                Pauli::Z => {
                    if one {
                        phase = phase.checked_neg().unwrap();
                    }
                }
            }
        }
        result[row] = amplitude.checked_mul(phase).unwrap();
    }
    result
}
fn inner(a: &[Cyclotomic8], b: &[Cyclotomic8]) -> Cyclotomic8 {
    a.iter().zip(b).fold(Cyclotomic8::ZERO, |sum, (&a, &b)| {
        sum.checked_add(a.conjugate().unwrap().checked_mul(b).unwrap())
            .unwrap()
    })
}
fn check(state: &StabilizerState, dense: &[Cyclotomic8]) {
    let n = state.qubits();
    for code in 0..4usize.pow(n as u32) {
        let axes = axes(code, n);
        let expected = inner(dense, &pauli_action(dense, &axes));
        let expected = if expected == Cyclotomic8::ONE {
            PauliExpectation::Positive
        } else if expected == Cyclotomic8::integer(-1) {
            PauliExpectation::Negative
        } else {
            assert_eq!(expected, Cyclotomic8::ZERO);
            PauliExpectation::Zero
        };
        assert_eq!(state.expectation(&axes).unwrap(), expected, "axes={axes:?}");
    }
    let generators: Vec<_> = state.generators().collect();
    assert_eq!(generators.len(), n);
    for generator in generators {
        assert_eq!(
            inner(dense, &pauli_action(dense, &generator.axes)),
            Cyclotomic8::integer(if generator.negative { -1 } else { 1 })
        );
    }
}
fn branch(
    dense: &[Cyclotomic8],
    axes: &[Pauli],
    outcome: bool,
) -> Option<(Vec<Cyclotomic8>, MeasurementProbability)> {
    let action = pauli_action(dense, axes);
    let half = Cyclotomic8::new([1, 0, 0, 0], 1);
    let mut projected: Vec<_> = dense
        .iter()
        .zip(action)
        .map(|(&a, b)| {
            a.checked_add(if outcome { b.checked_neg().unwrap() } else { b })
                .unwrap()
                .checked_mul(half)
                .unwrap()
        })
        .collect();
    let probability = inner(&projected, &projected);
    if probability == Cyclotomic8::ZERO {
        return None;
    }
    let kind = if probability == Cyclotomic8::ONE {
        MeasurementProbability::Certain
    } else {
        assert_eq!(probability, half);
        for a in &mut projected {
            *a = a.checked_mul(Cyclotomic8::new([0, 1, 0, -1], 0)).unwrap();
        }
        MeasurementProbability::Half
    };
    Some((projected, kind))
}
#[test]
fn random_clifford_states_and_measurement_branches_match_exact_dense_semantics() {
    for seed in 0..72u64 {
        let mut random = Random(seed);
        let n = 1 + seed as usize % 3;
        let mut gates = vec![];
        let mut state = StabilizerState::zero(n, StabilizerLimits::default()).unwrap();
        for _ in 0..14 {
            let q = random.below(n);
            let phase = RationalPhase::new(random.below(4) as i128, 2).unwrap();
            let gate = match random.below(4) {
                0 => Gate::H(q),
                1 => Gate::ZPhase { qubit: q, phase },
                2 => Gate::XPhase { qubit: q, phase },
                _ if n > 1 => Gate::Cnot {
                    control: q,
                    target: (q + 1) % n,
                },
                _ => Gate::H(q),
            };
            state.apply(gate).unwrap();
            gates.push(gate);
        }
        let program = Program::new(n, gates, ProgramLimits::default()).unwrap();
        let from_program =
            StabilizerState::from_program(&program, StabilizerLimits::default()).unwrap();
        assert_eq!(from_program, state);
        let matrix = evaluate(
            &program.to_graph().unwrap(),
            EvaluationLimits {
                max_edges: 256,
                ..EvaluationLimits::default()
            },
        )
        .unwrap();
        let dense: Vec<_> = (0..1 << n).map(|row| matrix.get(row, 0).unwrap()).collect();
        check(&state, &dense);
        for outcome in [false, true] {
            let mut measured = state.clone();
            let mut dense = dense.clone();
            for _ in 0..4 {
                let axes = axes(random.below(4usize.pow(n as u32)), n);
                let before = measured.clone();
                let result = measured.postselect(&axes, outcome);
                if let Some((projected, probability)) = branch(&dense, &axes, outcome) {
                    assert_eq!(
                        result.unwrap(),
                        MeasurementReport {
                            outcome,
                            probability
                        }
                    );
                    dense = projected;
                    check(&measured, &dense);
                } else {
                    assert_eq!(result, Err(Error::ImpossibleMeasurement));
                    assert_eq!(measured, before);
                }
            }
        }
    }
}
#[test]
fn bell_measurement_feedforward_and_pauli_updates_have_exact_probabilities() {
    let mut bell = StabilizerState::zero(2, StabilizerLimits::default()).unwrap();
    bell.apply(Gate::H(0)).unwrap();
    bell.apply(Gate::Cnot {
        control: 0,
        target: 1,
    })
    .unwrap();
    assert_eq!(
        bell.expectation(&[Pauli::X, Pauli::X]).unwrap(),
        PauliExpectation::Positive
    );
    assert_eq!(
        bell.expectation(&[Pauli::Y, Pauli::Y]).unwrap(),
        PauliExpectation::Negative
    );
    for outcome in [false, true] {
        let mut state = bell.clone();
        assert_eq!(
            state.postselect_z(0, outcome).unwrap().probability,
            MeasurementProbability::Half
        );
        assert_eq!(
            state.postselect_z(1, outcome).unwrap().probability,
            MeasurementProbability::Certain
        );
        state
            .apply_if(
                outcome,
                Gate::XPhase {
                    qubit: 1,
                    phase: RationalPhase::new(1, 1).unwrap(),
                },
            )
            .unwrap();
        assert_eq!(
            state.expectation(&[Pauli::I, Pauli::Z]).unwrap(),
            PauliExpectation::Positive
        );
        for axis in [Pauli::I, Pauli::X, Pauli::Y, Pauli::Z] {
            let mut applied = state.clone();
            applied.apply_pauli(0, axis).unwrap();
            let mut dense = vec![Cyclotomic8::ZERO; 4];
            dense[usize::from(outcome) * 2] = Cyclotomic8::ONE;
            check(&applied, &pauli_action(&dense, &[axis, Pauli::I]));
        }
    }
}
#[test]
fn equality_is_explicitly_density_equality_not_tableau_or_global_ket_phase() {
    let zero = StabilizerState::zero(2, StabilizerLimits::default()).unwrap();
    let mut other = zero.clone();
    other
        .apply(Gate::Cnot {
            control: 0,
            target: 1,
        })
        .unwrap();
    assert_ne!(zero, other);
    assert!(zero.equivalent(&other).unwrap());
    assert!(other.equivalent(&zero).unwrap());
    for axis in [Pauli::X, Pauli::Z, Pauli::X, Pauli::Z] {
        other.apply_pauli(0, axis).unwrap();
    }
    assert!(zero.equivalent(&other).unwrap());
    other.apply(Gate::H(0)).unwrap();
    assert!(!zero.equivalent(&other).unwrap());
    assert!(!other.equivalent(&zero).unwrap());
    assert_eq!(
        zero.equivalent(&StabilizerState::zero(1, StabilizerLimits::default()).unwrap()),
        Err(Error::ShapeMismatch)
    );
    let empty = StabilizerState::zero(
        0,
        StabilizerLimits {
            max_qubits: 0,
            max_work: 0,
        },
    )
    .unwrap();
    assert_eq!(empty.expectation(&[]).unwrap(), PauliExpectation::Positive);
    assert!(empty.equivalent(&empty).unwrap());
    let mut empty = empty;
    assert_eq!(
        empty.postselect(&[], false).unwrap().probability,
        MeasurementProbability::Certain
    );
    assert_eq!(
        empty.postselect(&[], true),
        Err(Error::ImpossibleMeasurement)
    );
}
#[test]
fn invalid_operations_scalars_and_limits_never_partially_modify_state() {
    let mut state = StabilizerState::zero(1, StabilizerLimits::default()).unwrap();
    let before = state.clone();
    let t = Gate::ZPhase {
        qubit: 0,
        phase: RationalPhase::new(1, 4).unwrap(),
    };
    for gate in [
        Gate::H(1),
        Gate::Cnot {
            control: 0,
            target: 0,
        },
        Gate::Cnot {
            control: 0,
            target: 1,
        },
    ] {
        assert_eq!(state.apply(gate), Err(Error::InvalidQubit));
        assert_eq!(state, before);
    }
    for gate in [
        t,
        Gate::XPhase {
            qubit: 0,
            phase: RationalPhase::new(1, 3).unwrap(),
        },
    ] {
        assert_eq!(
            state.apply(gate),
            Err(Error::UnsupportedStabilizerOperation)
        );
        assert_eq!(
            state.apply_if(false, gate),
            Err(Error::UnsupportedStabilizerOperation)
        );
        assert_eq!(state, before);
    }
    assert_eq!(state.apply_pauli(1, Pauli::X), Err(Error::InvalidQubit));
    assert_eq!(state.postselect_z(1, false), Err(Error::InvalidQubit));
    assert_eq!(state.expectation(&[]), Err(Error::ShapeMismatch));
    assert_eq!(state.postselect(&[], false), Err(Error::ShapeMismatch));
    assert_eq!(state, before);
    for (limits, name) in [
        (
            StabilizerLimits {
                max_qubits: 0,
                max_work: 100,
            },
            "max_qubits",
        ),
        (
            StabilizerLimits {
                max_qubits: 1,
                max_work: 3,
            },
            "max_work",
        ),
    ] {
        assert!(matches!(
            StabilizerState::zero(1, limits),
            Err(Error::StabilizerLimit(Some(n))) if n == name
        ));
    }
    assert!(matches!(
        StabilizerState::zero(
            usize::MAX,
            StabilizerLimits {
                max_qubits: usize::MAX,
                max_work: usize::MAX
            }
        ),
        Err(Error::StabilizerLimit(None))
    ));
    let mut small = StabilizerState::zero(
        1,
        StabilizerLimits {
            max_qubits: 1,
            max_work: 15,
        },
    )
    .unwrap();
    let snapshot = small.clone();
    assert_eq!(
        small.apply(Gate::H(0)),
        Err(Error::StabilizerLimit(Some("max_work")))
    );
    assert_eq!(
        small.apply_pauli(0, Pauli::X),
        Err(Error::StabilizerLimit(Some("max_work")))
    );
    assert_eq!(
        small.postselect_z(0, false),
        Err(Error::StabilizerLimit(Some("max_work")))
    );
    assert_eq!(
        small.expectation(&[Pauli::Z]),
        Err(Error::StabilizerLimit(Some("max_work")))
    );
    assert_eq!(
        small.equivalent(&small),
        Err(Error::StabilizerLimit(Some("max_work")))
    );
    small.apply_if(false, Gate::H(0)).unwrap();
    assert_eq!(small, snapshot);
    let program = Program::new(1, vec![Gate::H(0)], ProgramLimits::default()).unwrap();
    assert!(matches!(
        StabilizerState::from_program(
            &program,
            StabilizerLimits {
                max_qubits: 1,
                max_work: 19
            }
        ),
        Err(Error::StabilizerLimit(Some("max_work")))
    ));
    let mut program = program;
    program.multiply_scalar(Cyclotomic8::omega(1)).unwrap();
    assert!(matches!(
        StabilizerState::from_program(&program, StabilizerLimits::default()),
        Err(Error::UnsupportedStabilizerOperation)
    ));
    let program = Program::new(1, vec![t], ProgramLimits::default()).unwrap();
    assert!(matches!(
        StabilizerState::from_program(&program, StabilizerLimits::default()),
        Err(Error::UnsupportedStabilizerOperation)
    ));
}
#[test]
fn large_ghz_state_uses_tableaux_without_dense_amplitudes() {
    let n = 1024;
    let mut state = StabilizerState::zero(n, StabilizerLimits::default()).unwrap();
    state.apply(Gate::H(0)).unwrap();
    for target in 1..n {
        state.apply(Gate::Cnot { control: 0, target }).unwrap();
    }
    assert_eq!(
        state.expectation(&vec![Pauli::X; n]).unwrap(),
        PauliExpectation::Positive
    );
    let mut zz = vec![Pauli::I; n];
    zz[0] = Pauli::Z;
    zz[n - 1] = Pauli::Z;
    assert_eq!(state.expectation(&zz).unwrap(), PauliExpectation::Positive);
    assert_eq!(
        state.postselect_z(0, true).unwrap().probability,
        MeasurementProbability::Half
    );
    assert_eq!(
        state.postselect_z(n - 1, true).unwrap().probability,
        MeasurementProbability::Certain
    );
}

#[test]
fn work_budgets_are_inclusive_and_branch_failures_preserve_the_state() {
    let limits = StabilizerLimits {
        max_qubits: 1,
        max_work: 32,
    };
    let mut state = StabilizerState::zero(1, limits).unwrap();
    state.apply(Gate::H(0)).unwrap();
    assert_eq!(
        state.expectation(&[Pauli::Z]).unwrap(),
        PauliExpectation::Zero
    );
    assert_eq!(
        state.postselect_z(0, true).unwrap().probability,
        MeasurementProbability::Half
    );
    assert_eq!(
        state.postselect_z(0, true).unwrap().probability,
        MeasurementProbability::Certain
    );
    let before = state.clone();
    assert_eq!(
        state.postselect_z(0, false),
        Err(Error::ImpossibleMeasurement)
    );
    assert_eq!(state, before);
    let program = Program::new(1, vec![Gate::H(0)], ProgramLimits::default()).unwrap();
    assert!(matches!(
        StabilizerState::from_program(
            &program,
            StabilizerLimits {
                max_qubits: 1,
                max_work: 35
            }
        ),
        Err(Error::StabilizerLimit(Some("max_work")))
    ));
    assert!(
        StabilizerState::from_program(
            &program,
            StabilizerLimits {
                max_qubits: 1,
                max_work: 36
            }
        )
        .is_ok()
    );
}

#[test]
fn y_signs_and_negative_generators_follow_single_qubit_pauli_algebra() {
    let mut state = StabilizerState::zero(1, StabilizerLimits::default()).unwrap();
    state.apply(Gate::H(0)).unwrap();
    state
        .apply(Gate::ZPhase {
            qubit: 0,
            phase: RationalPhase::new(1, 2).unwrap(),
        })
        .unwrap();
    assert_eq!(
        state.generators().collect::<Vec<_>>(),
        vec![SignedPauli {
            negative: false,
            axes: vec![Pauli::Y]
        }]
    );
    state.apply(Gate::H(0)).unwrap();
    assert_eq!(
        state.expectation(&[Pauli::Y]).unwrap(),
        PauliExpectation::Negative
    );
    state
        .apply(Gate::ZPhase {
            qubit: 0,
            phase: RationalPhase::new(1, 2).unwrap(),
        })
        .unwrap();
    assert_eq!(
        state.expectation(&[Pauli::X]).unwrap(),
        PauliExpectation::Positive
    );
    let mut one = StabilizerState::zero(1, StabilizerLimits::default()).unwrap();
    one.apply_pauli(0, Pauli::X).unwrap();
    let mut also_one = StabilizerState::zero(1, StabilizerLimits::default()).unwrap();
    also_one
        .apply(Gate::XPhase {
            qubit: 0,
            phase: RationalPhase::new(1, 1).unwrap(),
        })
        .unwrap();
    assert!(one.equivalent(&also_one).unwrap());
    assert!(also_one.equivalent(&one).unwrap());
}

#[test]
fn clifford_unitary_comparison_checks_both_pauli_bases_and_explicit_scalar_norm() {
    let limits = StabilizerLimits::default();
    let p = |gates| Program::new(1, gates, ProgramLimits::default()).unwrap();
    let z = Gate::ZPhase {
        qubit: 0,
        phase: RationalPhase::new(1, 1).unwrap(),
    };
    let x = Gate::XPhase {
        qubit: 0,
        phase: RationalPhase::new(1, 1).unwrap(),
    };
    let identity = p(vec![]);
    let phase = p(vec![z]);
    assert!(
        StabilizerState::from_program(&identity, limits)
            .unwrap()
            .equivalent(&StabilizerState::from_program(&phase, limits).unwrap())
            .unwrap()
    );
    assert!(!equivalent_clifford_programs_up_to_global_phase(&identity, &phase, limits).unwrap());
    let a = p(vec![x, z]);
    let b = p(vec![z, x]);
    assert!(equivalent_clifford_programs_up_to_global_phase(&a, &b, limits).unwrap());
    let mut global = a.clone();
    global.multiply_scalar(Cyclotomic8::omega(1)).unwrap();
    assert!(equivalent_clifford_programs_up_to_global_phase(&global, &b, limits).unwrap());
    for scalar in [Cyclotomic8::ZERO, Cyclotomic8::integer(2)] {
        let mut nonunit = p(vec![]);
        nonunit.multiply_scalar(scalar).unwrap();
        assert_eq!(
            equivalent_clifford_programs_up_to_global_phase(&identity, &nonunit, limits),
            Err(Error::UnsupportedStabilizerOperation)
        );
    }
    let t = p(vec![Gate::ZPhase {
        qubit: 0,
        phase: RationalPhase::new(1, 4).unwrap(),
    }]);
    assert_eq!(
        equivalent_clifford_programs_up_to_global_phase(&t, &t, limits),
        Err(Error::UnsupportedStabilizerOperation)
    );
    let different = Program::new(0, vec![], ProgramLimits::default()).unwrap();
    assert_eq!(
        equivalent_clifford_programs_up_to_global_phase(&identity, &different, limits),
        Err(Error::ShapeMismatch)
    );
    assert_eq!(
        equivalent_clifford_programs_up_to_global_phase(
            &identity,
            &identity,
            StabilizerLimits {
                max_qubits: 0,
                ..limits
            }
        ),
        Err(Error::StabilizerLimit(Some("max_qubits")))
    );
    assert_eq!(
        equivalent_clifford_programs_up_to_global_phase(
            &identity,
            &identity,
            StabilizerLimits {
                max_work: 11,
                ..limits
            }
        ),
        Err(Error::StabilizerLimit(Some("max_work")))
    );
    assert!(
        equivalent_clifford_programs_up_to_global_phase(
            &identity,
            &identity,
            StabilizerLimits {
                max_work: 12,
                ..limits
            }
        )
        .unwrap()
    );
}
#[test]
fn projective_unitary_comparison_matches_independent_exact_matrix_cross_products() {
    let limits = StabilizerLimits::default();
    let s = Gate::ZPhase {
        qubit: 0,
        phase: RationalPhase::new(1, 2).unwrap(),
    };
    let choices = [
        Gate::H(0),
        s,
        Gate::XPhase {
            qubit: 0,
            phase: RationalPhase::new(1, 2).unwrap(),
        },
    ];
    let mut programs = vec![];
    for length in 0..=3 {
        for mut code in 0..3usize.pow(length) {
            let gates = (0..length)
                .map(|_| {
                    let gate = choices[code % 3];
                    code /= 3;
                    gate
                })
                .collect();
            let program = Program::new(1, gates, ProgramLimits::default()).unwrap();
            let matrix =
                evaluate(&program.to_graph().unwrap(), EvaluationLimits::default()).unwrap();
            programs.push((program, matrix));
        }
    }
    for (left, a) in &programs {
        for (right, b) in &programs {
            let pivot = a
                .data()
                .iter()
                .position(|&x| x != Cyclotomic8::ZERO)
                .unwrap();
            let expected = a.data().iter().zip(b.data()).all(|(&x, &y)| {
                x.checked_mul(b.data()[pivot]).unwrap() == y.checked_mul(a.data()[pivot]).unwrap()
            });
            assert_eq!(
                equivalent_clifford_programs_up_to_global_phase(left, right, limits).unwrap(),
                expected
            );
        }
    }
}

#[test]
fn large_clifford_unitary_equivalence_uses_both_bases_without_dense_matrices() {
    let n = 1024;
    let mut gates = vec![Gate::H(0)];
    gates.extend((1..n).map(|target| Gate::Cnot { control: 0, target }));
    let limits = ProgramLimits {
        max_qubits: n,
        max_gates: n + 2,
    };
    let left = Program::new(n, gates.clone(), limits).unwrap();
    gates.extend([Gate::H(n - 1), Gate::H(n - 1)]);
    let mut right = Program::new(n, gates, limits).unwrap();
    right.multiply_scalar(Cyclotomic8::omega(3)).unwrap();
    assert!(
        equivalent_clifford_programs_up_to_global_phase(&left, &right, StabilizerLimits::default())
            .unwrap()
    );
}
