// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{
    circuit::Gate,
    program::{Program, ProgramLimits},
    rewrite::{SemanticVerification, Verification},
    routing::*,
    *,
};

fn program(n: usize, gates: Vec<Gate>) -> Program {
    Program::new(n, gates, ProgramLimits::default()).unwrap()
}
fn symbolic() -> RoutingOptions {
    RoutingOptions {
        verification: Verification::NotRequested,
        ..RoutingOptions::default()
    }
}
fn apply_cnot(bits: usize, n: usize, control: usize, target: usize) -> usize {
    bits ^ (((bits >> (n - 1 - control)) & 1) << (n - 1 - target))
}
#[test]
fn every_small_topology_and_direction_matches_the_basis_definition() {
    // All simple graphs through four vertices, including disconnected/cyclic ones.
    for n in 2..=4 {
        let pairs: Vec<_> = (0..n)
            .flat_map(|a| (a + 1..n).map(move |b| (a, b)))
            .collect();
        for mask in 0..1usize << pairs.len() {
            let edges: Vec<_> = pairs
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(_, p)| *p)
                .collect();
            let map = CouplingMap::new(n, &edges, CouplingLimits::default()).unwrap();
            for control in 0..n {
                for target in 0..n {
                    if target == control {
                        continue;
                    }
                    // Independent reachability and distance via repeated relaxation.
                    let mut distance = vec![n; n];
                    distance[control] = 0;
                    for _ in 0..n {
                        for &(a, b) in &edges {
                            distance[a] = distance[a].min(distance[b] + 1);
                            distance[b] = distance[b].min(distance[a] + 1);
                        }
                    }
                    let source = program(n, vec![Gate::Cnot { control, target }]);
                    let before = source.clone();
                    let routed = route(&source, &map, symbolic());
                    assert_eq!(source, before);
                    if distance[target] == n {
                        assert!(matches!(routed, Err(Error::NoRoute)));
                        continue;
                    }
                    let report = routed.unwrap();
                    assert_eq!(report.swaps, 2 * (distance[target] - 1));
                    assert_eq!(report.cnot_before, 1);
                    assert_eq!(report.cnot_after, 1 + 6 * (distance[target] - 1));
                    assert_eq!(report.program.qubits(), n);
                    for input in 0..1 << n {
                        let mut result = input;
                        for &gate in report.program.gates() {
                            let Gate::Cnot {
                                control: c,
                                target: t,
                            } = gate
                            else {
                                panic!("unexpected gate")
                            };
                            assert!(map.allows(c, t));
                            result = apply_cnot(result, n, c, t);
                        }
                        assert_eq!(result, apply_cnot(input, n, control, target));
                    }
                }
            }
        }
    }
}

#[test]
fn mixed_gates_scalar_and_wire_order_are_exact() {
    let map = CouplingMap::new(4, &[(3, 2), (2, 1), (1, 0)], CouplingLimits::default()).unwrap();
    let mut source = program(
        4,
        vec![
            Gate::H(0),
            Gate::ZPhase {
                qubit: 0,
                phase: RationalPhase::new(1, 4).unwrap(),
            },
            Gate::Cnot {
                control: 0,
                target: 3,
            },
            Gate::XPhase {
                qubit: 1,
                phase: RationalPhase::new(3, 2).unwrap(),
            },
            Gate::Cnot {
                control: 3,
                target: 1,
            },
            Gate::H(2),
        ],
    );
    source
        .multiply_scalar(
            Cyclotomic8::omega(3)
                .checked_mul(Cyclotomic8::integer(3))
                .unwrap(),
        )
        .unwrap();
    let limits = EvaluationLimits {
        max_edges: 2048,
        max_entries: 65536,
        max_work: 20_000_000,
    };
    let report = route(
        &source,
        &map,
        RoutingOptions {
            verification: Verification::Exact(limits),
            ..RoutingOptions::default()
        },
    )
    .unwrap();
    assert_eq!(
        report.verification_basis,
        RoutingVerificationBasis::ExactMatrix
    );
    assert_eq!(report.semantics, SemanticVerification::Exact);
    assert_eq!(report.program.scalar(), source.scalar());
    assert_eq!(report.swaps, 6);
    assert_eq!(report.cnot_after, 20);
    assert_eq!(
        evaluate(&source.to_graph().unwrap(), limits).unwrap(),
        evaluate(&report.program.to_graph().unwrap(), limits).unwrap()
    );
    // All one-qubit gates retain their original order and logical operands.
    let singles = |p: &Program| {
        p.gates()
            .iter()
            .copied()
            .filter(|g| !matches!(g, Gate::Cnot { .. }))
            .collect::<Vec<_>>()
    };
    assert_eq!(singles(&source), singles(&report.program));
}

#[test]
fn topology_validation_canonicalization_and_deterministic_ties() {
    let limits = CouplingLimits {
        max_qubits: 4,
        max_edges: 4,
    };
    let map = CouplingMap::new(4, &[(0, 2), (2, 3), (0, 1), (1, 3)], limits).unwrap();
    assert_eq!(map.qubits(), 4);
    assert!(map.allows(2, 0));
    assert!(!map.allows(0, 0));
    assert!(!map.allows(4, 0));
    assert!(!map.allows(0, 4));
    let report = route(
        &program(
            4,
            vec![Gate::Cnot {
                control: 0,
                target: 3,
            }],
        ),
        &map,
        symbolic(),
    )
    .unwrap();
    assert_eq!(
        report.program.gates()[0],
        Gate::Cnot {
            control: 0,
            target: 1
        }
    );
    assert_eq!(
        report.program.gates()[3],
        Gate::Cnot {
            control: 1,
            target: 3
        }
    );
    let dedup = CouplingMap::new(2, &[(0, 1), (1, 0), (0, 1)], CouplingLimits::default()).unwrap();
    assert_eq!(
        dedup,
        CouplingMap::new(2, &[(0, 1)], CouplingLimits::default()).unwrap()
    );
    for edges in [vec![(0, 0)], vec![(0, 2)], vec![(2, 0)]] {
        assert_eq!(
            CouplingMap::new(2, &edges, limits),
            Err(Error::InvalidQubit)
        );
    }
    assert_eq!(
        CouplingMap::new(5, &[], limits),
        Err(Error::RoutingLimit(Some("max_qubits")))
    );
    assert_eq!(
        CouplingMap::new(2, &[(0, 1); 5], limits),
        Err(Error::RoutingLimit(Some("max_edges")))
    );
}

#[test]
fn limits_are_inclusive_and_fail_atomically() {
    let source = program(
        3,
        vec![Gate::Cnot {
            control: 0,
            target: 2,
        }],
    );
    let before = source.clone();
    let map = CouplingMap::new(3, &[(0, 1), (1, 2)], CouplingLimits::default()).unwrap();
    let report = route(&source, &map, symbolic()).unwrap();
    // One input, one degree probe, 2*n BFS setup, three adjacency entries,
    // and seven emitted CNOTs: an independent work-budget boundary.
    assert_eq!(report.work_consumed, 1 + 1 + 6 + 3 + 7);
    let options = RoutingOptions {
        limits: ProgramLimits {
            max_qubits: 3,
            max_gates: 7,
        },
        max_work: report.work_consumed,
        ..symbolic()
    };
    assert_eq!(
        route(&source, &map, options).unwrap().program,
        report.program
    );
    for max_work in 0..report.work_consumed {
        assert!(matches!(
            route(
                &source,
                &map,
                RoutingOptions {
                    max_work,
                    ..options
                }
            ),
            Err(Error::RoutingLimit(Some("max_work")))
        ));
    }
    for max_gates in 0..7 {
        assert!(matches!(
            route(
                &source,
                &map,
                RoutingOptions {
                    limits: ProgramLimits {
                        max_qubits: 3,
                        max_gates
                    },
                    ..options
                }
            ),
            Err(Error::ProgramLimit(Some("max_gates")))
        ));
    }
    assert!(matches!(
        route(
            &source,
            &map,
            RoutingOptions {
                limits: ProgramLimits {
                    max_qubits: 2,
                    max_gates: 7
                },
                ..options
            }
        ),
        Err(Error::ProgramLimit(Some("max_qubits")))
    ));
    let wrong = CouplingMap::new(2, &[], CouplingLimits::default()).unwrap();
    assert!(matches!(
        route(&source, &wrong, options),
        Err(Error::ShapeMismatch)
    ));
    assert_eq!(source, before);
    assert!(matches!(
        route(
            &source,
            &map,
            RoutingOptions {
                verification: Verification::Exact(EvaluationLimits {
                    max_edges: 0,
                    ..EvaluationLimits::default()
                }),
                ..options
            }
        ),
        Err(Error::EvaluationLimit(Some("max_edges")))
    ));
}

#[test]
fn disconnected_unused_wires_symbolic_phases_and_zero_width_are_supported() {
    let map = CouplingMap::new(8, &[(0, 1)], CouplingLimits::default()).unwrap();
    let source = program(
        8,
        vec![
            Gate::H(7),
            Gate::Cnot {
                control: 0,
                target: 1,
            },
            Gate::ZPhase {
                qubit: 4,
                phase: RationalPhase::new(1, 3).unwrap(),
            },
        ],
    );
    let report = route(&source, &map, RoutingOptions::default()).unwrap();
    assert_eq!(report.program, source);
    assert_eq!(
        report.verification_basis,
        RoutingVerificationBasis::Unchanged
    );
    let empty = program(0, vec![]);
    let map0 = CouplingMap::new(
        0,
        &[],
        CouplingLimits {
            max_qubits: 0,
            max_edges: 0,
        },
    )
    .unwrap();
    let report = route(
        &empty,
        &map0,
        RoutingOptions {
            limits: ProgramLimits {
                max_qubits: 0,
                max_gates: 0,
            },
            max_work: 0,
            ..RoutingOptions::default()
        },
    )
    .unwrap();
    assert_eq!(report.program, empty);
    assert_eq!(report.work_consumed, 0);
    let mut source = program(
        3,
        vec![
            Gate::Cnot {
                control: 0,
                target: 2,
            },
            Gate::ZPhase {
                qubit: 0,
                phase: RationalPhase::new(1, 3).unwrap(),
            },
        ],
    );
    let map = CouplingMap::new(3, &[(0, 1), (1, 2)], CouplingLimits::default()).unwrap();
    assert!(matches!(
        route(&source, &map, RoutingOptions::default()),
        Err(Error::UnsupportedPhase)
    ));
    assert_eq!(
        route(&source, &map, symbolic()).unwrap().semantics,
        SemanticVerification::NotRequested
    );
    source.multiply_scalar(Cyclotomic8::ZERO).unwrap();
    assert_eq!(
        route(&source, &map, symbolic()).unwrap().program.scalar(),
        Cyclotomic8::ZERO
    );
    let disconnected = CouplingMap::new(3, &[], CouplingLimits::default()).unwrap();
    assert!(matches!(
        route(&source, &disconnected, symbolic()),
        Err(Error::NoRoute)
    ));
}

#[test]
fn a_hundred_thousand_remote_gates_are_routed_without_dense_matrices() {
    let limits = ProgramLimits {
        max_qubits: 3,
        max_gates: 700_000,
    };
    let source = Program::new(
        3,
        (0..100_000)
            .map(|i| Gate::Cnot {
                control: if i % 2 == 0 { 0 } else { 2 },
                target: if i % 2 == 0 { 2 } else { 0 },
            })
            .collect(),
        limits,
    )
    .unwrap();
    let map = CouplingMap::new(3, &[(0, 1), (1, 2)], CouplingLimits::default()).unwrap();
    let report = route(
        &source,
        &map,
        RoutingOptions {
            limits,
            ..symbolic()
        },
    )
    .unwrap();
    assert_eq!(report.cnot_before, 100_000);
    assert_eq!(report.cnot_after, 700_000);
    assert_eq!(report.swaps, 200_000);
    for gate in report.program.gates() {
        let Gate::Cnot { control, target } = *gate else {
            panic!("unexpected gate")
        };
        assert!(map.allows(control, target));
    }
}
