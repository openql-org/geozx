// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use geozx::{
    circuit::{Circuit, Gate},
    *,
};
fn circuit(n: usize) -> Circuit {
    let space = Graph::default().space().clone();
    let p = space.standard_site().unwrap();
    Circuit::new(space, vec![p; n]).unwrap()
}
#[test]
fn gates_have_exact_matrices() {
    let l = EvaluationLimits::default();
    for (gate, expected) in [
        (
            Gate::H(0),
            vec![
                Cyclotomic8::new([0, 1, 0, -1], 1),
                Cyclotomic8::new([0, 1, 0, -1], 1),
                Cyclotomic8::new([0, 1, 0, -1], 1),
                Cyclotomic8::new([0, -1, 0, 1], 1),
            ],
        ),
        (
            Gate::ZPhase {
                qubit: 0,
                phase: RationalPhase::new(1, 4).unwrap(),
            },
            vec![
                Cyclotomic8::ONE,
                Cyclotomic8::ZERO,
                Cyclotomic8::ZERO,
                Cyclotomic8::omega(1),
            ],
        ),
        (
            Gate::XPhase {
                qubit: 0,
                phase: RationalPhase::new(1, 1).unwrap(),
            },
            vec![
                Cyclotomic8::ZERO,
                Cyclotomic8::ONE,
                Cyclotomic8::ONE,
                Cyclotomic8::ZERO,
            ],
        ),
    ] {
        let mut c = circuit(1);
        c.append(gate).unwrap();
        assert_eq!(evaluate(c.graph(), l).unwrap().data(), expected);
        assert_eq!(c.clone().into_graph(), *c.graph());
    }
    let mut c = circuit(0);
    assert_eq!(evaluate(c.graph(), l).unwrap().data(), &[Cyclotomic8::ONE]);
    assert_eq!(c.append(Gate::H(0)), Err(Error::InvalidQubit));
}
#[test]
fn cnot_truth_tables_include_spectator_and_reverse_control() {
    let l = EvaluationLimits::default();
    for (control, target) in [(0, 1), (1, 0), (0, 2), (2, 1)] {
        let mut c = circuit(3);
        c.append(Gate::Cnot { control, target }).unwrap();
        let m = evaluate(c.graph(), l).unwrap();
        for column in 0..8 {
            let expected = if column & (1 << (2 - control)) != 0 {
                column ^ (1 << (2 - target))
            } else {
                column
            };
            for row in 0..8 {
                assert_eq!(
                    m.get(row, column),
                    Some(if row == expected {
                        Cyclotomic8::ONE
                    } else {
                        Cyclotomic8::ZERO
                    })
                );
            }
        }
    }
}
#[test]
fn application_order_and_general_phase() {
    let mut c = circuit(2);
    c.append(Gate::H(0)).unwrap();
    c.append(Gate::Cnot {
        control: 0,
        target: 1,
    })
    .unwrap();
    let m = evaluate(c.graph(), EvaluationLimits::default()).unwrap();
    let inv = Cyclotomic8::new([0, 1, 0, -1], 1);
    for row in 0..4 {
        assert_eq!(
            m.get(row, 0),
            Some(if row == 0 || row == 3 {
                inv
            } else {
                Cyclotomic8::ZERO
            })
        );
    }
    c.append(Gate::ZPhase {
        qubit: 1,
        phase: RationalPhase::new(1, 3).unwrap(),
    })
    .unwrap();
    assert_eq!(
        evaluate(c.graph(), EvaluationLimits::default()),
        Err(Error::UnsupportedPhase)
    );
}
#[test]
fn rejects_invalid_qubits_and_nonlocal_gates_atomically() {
    let mut c = circuit(2);
    for gate in [
        Gate::H(2),
        Gate::Cnot {
            control: 2,
            target: 0,
        },
        Gate::Cnot {
            control: 0,
            target: 2,
        },
        Gate::Cnot {
            control: 0,
            target: 0,
        },
    ] {
        let before = c.clone();
        assert_eq!(c.append(gate), Err(Error::InvalidQubit));
        assert_eq!(c, before);
    }
    let mut space = EuclideanSpace::new(1);
    let p = space.add_site(Point::new(vec![0.]).unwrap()).unwrap();
    let q = space.add_site(Point::new(vec![0.]).unwrap()).unwrap();
    let mut c = Circuit::new(space.clone(), vec![p, q]).unwrap();
    let before = c.clone();
    assert_eq!(
        c.append(Gate::Cnot {
            control: 0,
            target: 1
        }),
        Err(Error::NonLocalEdge)
    );
    assert_eq!(c, before);
    c.append(Gate::H(1)).unwrap();
    assert_eq!(wire_cost(c.graph()).unwrap().value, 0.);
    assert_eq!(
        Circuit::new(EuclideanSpace::new(0), vec![q]),
        Err(Error::UnknownSite)
    );
}

#[test]
fn public_api_constructs_exact_toffoli() {
    let mut c = circuit(3);
    let t = RationalPhase::new(1, 4).unwrap();
    for gate in [
        Gate::H(2),
        Gate::Cnot {
            control: 1,
            target: 2,
        },
        Gate::ZPhase {
            qubit: 2,
            phase: t.negated(),
        },
        Gate::Cnot {
            control: 0,
            target: 2,
        },
        Gate::ZPhase { qubit: 2, phase: t },
        Gate::Cnot {
            control: 1,
            target: 2,
        },
        Gate::ZPhase {
            qubit: 2,
            phase: t.negated(),
        },
        Gate::Cnot {
            control: 0,
            target: 2,
        },
        Gate::ZPhase { qubit: 1, phase: t },
        Gate::ZPhase { qubit: 2, phase: t },
        Gate::H(2),
        Gate::Cnot {
            control: 0,
            target: 1,
        },
        Gate::ZPhase { qubit: 0, phase: t },
        Gate::ZPhase {
            qubit: 1,
            phase: t.negated(),
        },
        Gate::Cnot {
            control: 0,
            target: 1,
        },
    ] {
        c.append(gate).unwrap();
    }
    let m = evaluate(c.graph(), EvaluationLimits::default()).unwrap();
    for column in 0..8 {
        let expected = if column & 6 == 6 { column ^ 1 } else { column };
        for row in 0..8 {
            assert_eq!(
                m.get(row, column),
                Some(if row == expected {
                    Cyclotomic8::ONE
                } else {
                    Cyclotomic8::ZERO
                })
            );
        }
    }
}

#[test]
fn twenty_cnot_gates_on_five_qubits_fit_the_default_evaluation_budget() {
    let mut c = circuit(5);
    for _ in 0..20 {
        c.append(Gate::Cnot {
            control: 0,
            target: 4,
        })
        .unwrap();
    }
    assert!(c.graph().edges().count() <= EvaluationLimits::default().max_edges);
    let matrix = evaluate(c.graph(), EvaluationLimits::default()).unwrap();
    for row in 0..32 {
        for col in 0..32 {
            assert_eq!(
                matrix.get(row, col),
                Some(if row == col {
                    Cyclotomic8::ONE
                } else {
                    Cyclotomic8::ZERO
                })
            );
        }
    }
}
