// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{
    circuit::Gate,
    program::{Program, ProgramLimits},
    *,
};
fn sample(n: usize) -> Program {
    Program::new(
        n,
        vec![
            Gate::H(0),
            Gate::ZPhase {
                qubit: 0,
                phase: RationalPhase::new(1, 4).unwrap(),
            },
            Gate::Cnot {
                control: 0,
                target: 1,
            },
            Gate::XPhase {
                qubit: 1,
                phase: RationalPhase::new(3, 4).unwrap(),
            },
        ],
        ProgramLimits::default(),
    )
    .unwrap()
}
#[test]
fn adjoint_and_composition_match_matrix_algebra_including_nonunit_scalars() {
    let limits = ProgramLimits::default();
    let eval = EvaluationLimits {
        max_edges: 2048,
        ..EvaluationLimits::default()
    };
    let mut a = sample(2);
    a.multiply_scalar(
        Cyclotomic8::omega(1)
            .checked_mul(Cyclotomic8::integer(3))
            .unwrap(),
    )
    .unwrap();
    let before = a.clone();
    let adjoint = a.adjoint(limits).unwrap();
    assert_eq!(adjoint.adjoint(limits).unwrap(), a);
    let matrix = evaluate(&a.to_graph().unwrap(), eval).unwrap();
    assert_eq!(
        evaluate(&adjoint.to_graph().unwrap(), eval).unwrap(),
        matrix.adjoint(eval).unwrap()
    );
    let product = adjoint.compose(&a, limits).unwrap();
    let m = evaluate(&product.to_graph().unwrap(), eval).unwrap();
    for r in 0..4 {
        for c in 0..4 {
            assert_eq!(
                m.get(r, c),
                Some(Cyclotomic8::integer(if r == c { 9 } else { 0 }))
            );
        }
    }
    let b = Program::new(
        2,
        vec![
            Gate::H(1),
            Gate::Cnot {
                control: 1,
                target: 0,
            },
        ],
        limits,
    )
    .unwrap();
    let bm = evaluate(&b.to_graph().unwrap(), eval).unwrap();
    assert_eq!(
        evaluate(&a.compose(&b, limits).unwrap().to_graph().unwrap(), eval).unwrap(),
        matrix.compose(&bm, eval).unwrap()
    );
    assert_ne!(
        a.compose(&b, limits).unwrap().gates(),
        b.compose(&a, limits).unwrap().gates()
    );
    assert_eq!(a, before);
}
#[test]
fn tensor_offsets_every_gate_and_preserves_most_significant_wire_order() {
    let limits = ProgramLimits::default();
    let eval = EvaluationLimits {
        max_edges: 2048,
        ..EvaluationLimits::default()
    };
    let mut a = Program::new(1, vec![Gate::H(0)], limits).unwrap();
    a.multiply_scalar(Cyclotomic8::omega(2)).unwrap();
    let b = sample(2);
    let product = a.tensor(&b, limits).unwrap();
    assert_eq!(product.qubits(), 3);
    assert_eq!(
        evaluate(&product.to_graph().unwrap(), eval).unwrap(),
        evaluate(&a.to_graph().unwrap(), eval)
            .unwrap()
            .tensor(&evaluate(&b.to_graph().unwrap(), eval).unwrap(), eval)
            .unwrap()
    );
    assert_eq!(
        product.gates(),
        &[
            Gate::H(0),
            Gate::H(1),
            Gate::ZPhase {
                qubit: 1,
                phase: RationalPhase::new(1, 4).unwrap()
            },
            Gate::Cnot {
                control: 1,
                target: 2
            },
            Gate::XPhase {
                qubit: 2,
                phase: RationalPhase::new(3, 4).unwrap()
            }
        ]
    );
}
#[test]
fn scalar_only_zero_and_symbolic_programs_obey_the_same_contract() {
    let limits = ProgramLimits::default();
    let empty = Program::new(0, vec![], limits).unwrap();
    let a = sample(2);
    assert_eq!(a.tensor(&empty, limits).unwrap(), a);
    assert_eq!(empty.tensor(&a, limits).unwrap(), a);
    assert_eq!(empty.compose(&empty, limits).unwrap(), empty);
    let mut zero = a.clone();
    zero.multiply_scalar(Cyclotomic8::ZERO).unwrap();
    assert_eq!(zero.adjoint(limits).unwrap().scalar(), Cyclotomic8::ZERO);
    assert_eq!(
        zero.compose(&a, limits).unwrap().scalar(),
        Cyclotomic8::ZERO
    );
    let symbolic = Program::new(
        1,
        vec![Gate::ZPhase {
            qubit: 0,
            phase: RationalPhase::new(1, 3).unwrap(),
        }],
        limits,
    )
    .unwrap();
    assert_eq!(
        symbolic.adjoint(limits).unwrap().gates(),
        &[Gate::ZPhase {
            qubit: 0,
            phase: RationalPhase::new(5, 3).unwrap()
        }]
    );
    assert_eq!(
        symbolic.adjoint(limits).unwrap().adjoint(limits).unwrap(),
        symbolic
    );
    assert_eq!(
        Gate::Cnot {
            control: 0,
            target: 1
        }
        .adjoint(),
        Gate::Cnot {
            control: 0,
            target: 1
        }
    );
}
#[test]
fn limits_and_scalar_overflow_are_checked_without_mutating_inputs() {
    let a = sample(2);
    let before = a.clone();
    let limits = ProgramLimits::default();
    let exact = ProgramLimits {
        max_qubits: 4,
        max_gates: 8,
    };
    assert!(a.compose(&a, exact).is_ok());
    assert!(a.tensor(&a, exact).is_ok());
    for (limit, name) in [
        (
            ProgramLimits {
                max_qubits: 1,
                ..limits
            },
            "max_qubits",
        ),
        (
            ProgramLimits {
                max_gates: 3,
                ..limits
            },
            "max_gates",
        ),
    ] {
        assert_eq!(a.adjoint(limit), Err(Error::ProgramLimit(Some(name))));
        assert_eq!(a.compose(&a, limit), Err(Error::ProgramLimit(Some(name))));
        assert_eq!(a.tensor(&a, limit), Err(Error::ProgramLimit(Some(name))));
    }
    assert_eq!(
        a.tensor(
            &a,
            ProgramLimits {
                max_qubits: 3,
                ..exact
            }
        ),
        Err(Error::ProgramLimit(Some("max_qubits")))
    );
    assert_eq!(
        a.compose(
            &a,
            ProgramLimits {
                max_gates: 7,
                ..exact
            }
        ),
        Err(Error::ProgramLimit(Some("max_gates")))
    );
    let b = Program::new(1, vec![], limits).unwrap();
    assert_eq!(a.compose(&b, limits), Err(Error::BoundaryTypeMismatch));
    let mut big = Program::new(0, vec![], limits).unwrap();
    big.multiply_scalar(Cyclotomic8::integer(i128::MAX))
        .unwrap();
    assert_eq!(big.compose(&big, limits), Err(Error::ArithmeticOverflow));
    assert_eq!(big.tensor(&big, limits), Err(Error::ArithmeticOverflow));
    let mut bad = Program::new(0, vec![], limits).unwrap();
    bad.multiply_scalar(Cyclotomic8::new([0, i128::MIN, 0, 0], 0))
        .unwrap();
    assert_eq!(bad.adjoint(limits), Err(Error::ArithmeticOverflow));
    assert_eq!(a, before);
}

#[test]
fn a_hundred_thousand_gates_compose_without_matrix_or_scalar_expansion() {
    let limits = ProgramLimits {
        max_qubits: 4,
        max_gates: 200_000,
    };
    let program = Program::new(
        2,
        (0..100_000)
            .map(|i| {
                if i % 2 == 0 {
                    Gate::H(0)
                } else {
                    Gate::Cnot {
                        control: 0,
                        target: 1,
                    }
                }
            })
            .collect(),
        limits,
    )
    .unwrap();
    let adjoint = program.adjoint(limits).unwrap();
    assert_eq!(adjoint.gates().len(), 100_000);
    assert_eq!(adjoint.adjoint(limits).unwrap(), program);
    let composed = adjoint.compose(&program, limits).unwrap();
    assert_eq!(composed.qubits(), 2);
    assert_eq!(composed.gates().len(), 200_000);
    let parallel = program.tensor(&program, limits).unwrap();
    assert_eq!(parallel.qubits(), 4);
    assert_eq!(parallel.gates().len(), 200_000);
    assert_eq!(parallel.scalar(), Cyclotomic8::ONE);
}
