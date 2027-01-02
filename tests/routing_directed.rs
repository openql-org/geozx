// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{
    Cyclotomic8 as C, Error, EvaluationLimits, RationalPhase,
    circuit::Gate,
    program::{Program, ProgramLimits},
    rewrite::{SemanticVerification, Verification},
    routing::*,
};
fn program(n: usize, gates: Vec<Gate>) -> Program {
    Program::new(n, gates, ProgramLimits::default()).unwrap()
}
fn unverified() -> RoutingOptions {
    RoutingOptions {
        verification: Verification::NotRequested,
        ..RoutingOptions::default()
    }
}
// Direct state-vector action of the defining H matrix and CNOT bit permutation.
// This oracle uses no graph, circuit builder, evaluator or stabilizer tableau.
fn basis_column(program: &Program, input: usize) -> Vec<C> {
    let n = program.qubits();
    let mut state = vec![C::ZERO; 1 << n];
    state[input] = program.scalar();
    for &gate in program.gates() {
        match gate {
            Gate::H(q) => {
                let bit = 1 << (n - 1 - q);
                for zero in 0..1 << n {
                    if zero & bit != 0 {
                        continue;
                    }
                    let (a, b) = (state[zero], state[zero | bit]);
                    state[zero] = a
                        .checked_add(b)
                        .unwrap()
                        .checked_mul(C::inv_sqrt_two())
                        .unwrap();
                    state[zero | bit] = a
                        .checked_sub(b)
                        .unwrap()
                        .checked_mul(C::inv_sqrt_two())
                        .unwrap();
                }
            }
            Gate::Cnot { control, target } => {
                let c = 1 << (n - 1 - control);
                let t = 1 << (n - 1 - target);
                for zero in 0..1 << n {
                    if zero & c != 0 && zero & t == 0 {
                        state.swap(zero, zero | t);
                    }
                }
            }
            _ => panic!("oracle accepts H and CNOT only"),
        }
    }
    state
}
fn assert_native(program: &Program, map: &CouplingMap) {
    for &gate in program.gates() {
        if let Gate::Cnot { control, target } = gate {
            assert!(map.allows(control, target));
        }
    }
}
#[test]
fn every_small_directed_topology_matches_the_exact_basis_definition() {
    let n = 3;
    let pairs: Vec<_> = (0..n)
        .flat_map(|a| (0..n).filter(move |&b| b != a).map(move |b| (a, b)))
        .collect();
    let mut reversed = 0;
    for mask in 0..1usize << pairs.len() {
        let arcs: Vec<_> = pairs
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, p)| *p)
            .collect();
        let map = CouplingMap::new_directed(n, &arcs, CouplingLimits::default()).unwrap();
        for &(control, target) in &pairs {
            // Reachability is weak: an arc can be used in reverse via H conjugation.
            let mut dist = vec![n; n];
            dist[control] = 0;
            for _ in 0..n {
                for &(a, b) in &arcs {
                    dist[a] = dist[a].min(dist[b] + 1);
                    dist[b] = dist[b].min(dist[a] + 1);
                }
            }
            let source = program(n, vec![Gate::Cnot { control, target }]);
            let result = route(&source, &map, unverified());
            if dist[target] == n {
                assert!(matches!(result, Err(Error::NoRoute)));
                continue;
            }
            let report = result.unwrap();
            assert_native(&report.program, &map);
            assert_eq!(report.swaps, 2 * (dist[target] - 1));
            assert_eq!(report.cnot_after, 1 + 6 * (dist[target] - 1));
            assert_eq!(report.added_hadamards, 4 * report.direction_reversals);
            assert_eq!(
                report.program.gates().len(),
                report.cnot_after + report.added_hadamards
            );
            reversed += report.direction_reversals;
            for input in 0..1 << n {
                let output = input ^ (((input >> (n - 1 - control)) & 1) << (n - 1 - target));
                let column = basis_column(&report.program, input);
                for (row, value) in column.into_iter().enumerate() {
                    assert_eq!(value, if row == output { C::ONE } else { C::ZERO });
                }
            }
        }
    }
    assert!(reversed > 0);
}

#[test]
fn all_four_wire_chain_orientations_restore_entangled_spectators() {
    for mask in 0..8 {
        let arcs: Vec<_> = (0..3)
            .map(|a| {
                if mask & (1 << a) == 0 {
                    (a, a + 1)
                } else {
                    (a + 1, a)
                }
            })
            .collect();
        let map = CouplingMap::new_directed(4, &arcs, CouplingLimits::default()).unwrap();
        for (control, target) in [(0, 3), (3, 0), (1, 3), (2, 0)] {
            let mut source = program(
                4,
                vec![
                    Gate::H(1),
                    Gate::Cnot {
                        control: 1,
                        target: 2,
                    },
                    Gate::Cnot { control, target },
                    Gate::H(0),
                ],
            );
            source
                .multiply_scalar(C::omega(3).checked_mul(C::integer(3)).unwrap())
                .unwrap();
            let report = route(&source, &map, unverified()).unwrap();
            assert_eq!(report.program.scalar(), source.scalar());
            assert_native(&report.program, &map);
            for input in 0..16 {
                assert_eq!(
                    basis_column(&report.program, input),
                    basis_column(&source, input)
                );
            }
        }
    }
}

#[test]
fn reverse_only_native_cnot_has_four_hadamards_and_no_extra_scalar() {
    let map = CouplingMap::new_directed(2, &[(1, 0)], CouplingLimits::default()).unwrap();
    let source = program(
        2,
        vec![Gate::Cnot {
            control: 0,
            target: 1,
        }],
    );
    let report = route(&source, &map, RoutingOptions::default()).unwrap();
    assert_eq!(
        report.program.gates(),
        &[
            Gate::H(0),
            Gate::H(1),
            Gate::Cnot {
                control: 1,
                target: 0
            },
            Gate::H(0),
            Gate::H(1)
        ]
    );
    assert_eq!(report.direction_reversals, 1);
    assert_eq!(report.added_hadamards, 4);
    assert_eq!(report.swaps, 0);
    assert_eq!(report.cnot_after, 1);
    assert_eq!(report.work_consumed, 1 + 1 + 5);
    assert_eq!(report.semantics, SemanticVerification::Exact);
    assert_eq!(
        report.verification_basis,
        RoutingVerificationBasis::ExactMatrix
    );
    for max_gates in 0..5 {
        assert!(matches!(
            route(
                &source,
                &map,
                RoutingOptions {
                    limits: ProgramLimits {
                        max_qubits: 2,
                        max_gates
                    },
                    ..unverified()
                }
            ),
            Err(Error::ProgramLimit(Some("max_gates")))
        ));
    }
    for max_work in 0..7 {
        assert!(matches!(
            route(
                &source,
                &map,
                RoutingOptions {
                    max_work,
                    ..unverified()
                }
            ),
            Err(Error::RoutingLimit(Some("max_work")))
        ));
    }
    assert!(
        route(
            &source,
            &map,
            RoutingOptions {
                limits: ProgramLimits {
                    max_qubits: 2,
                    max_gates: 5
                },
                max_work: 7,
                ..unverified()
            }
        )
        .is_ok()
    );
    assert_eq!(
        source.gates(),
        &[Gate::Cnot {
            control: 0,
            target: 1
        }]
    );
}

#[test]
fn directed_maps_retain_arc_identity_validation_and_canonical_order() {
    let limits = CouplingLimits {
        max_qubits: 3,
        max_edges: 3,
    };
    let map = CouplingMap::new_directed(3, &[(1, 0), (2, 1), (1, 0)], limits).unwrap();
    assert!(map.allows(1, 0));
    assert!(!map.allows(0, 1));
    assert!(!map.allows(0, 3));
    assert!(!map.allows(3, 0));
    assert!(!map.allows(1, 1));
    assert_eq!(
        map,
        CouplingMap::new_directed(3, &[(2, 1), (1, 0)], limits).unwrap()
    );
    assert_eq!(
        CouplingMap::new_directed(3, &[(1, 0); 4], limits),
        Err(Error::RoutingLimit(Some("max_edges")))
    );
    assert_eq!(
        CouplingMap::new_directed(4, &[], limits),
        Err(Error::RoutingLimit(Some("max_qubits")))
    );
    assert_eq!(
        CouplingMap::new_directed(3, &[(0, 3)], limits),
        Err(Error::InvalidQubit)
    );
    assert_eq!(
        CouplingMap::new_directed(3, &[(1, 1)], limits),
        Err(Error::InvalidQubit)
    );
    let bidirectional = CouplingMap::new_directed(2, &[(0, 1), (1, 0)], limits).unwrap();
    assert_eq!(
        bidirectional,
        CouplingMap::new(2, &[(0, 1)], limits).unwrap()
    );
    let source = program(
        2,
        vec![Gate::Cnot {
            control: 0,
            target: 1,
        }],
    );
    let report = route(&source, &bidirectional, RoutingOptions::default()).unwrap();
    assert_eq!(report.program, source);
    assert_eq!(report.direction_reversals, 0);
    assert_eq!(report.added_hadamards, 0);
    assert_eq!(
        report.verification_basis,
        RoutingVerificationBasis::Unchanged
    );
    let empty = CouplingMap::new_directed(0, &[], limits).unwrap();
    assert_eq!(
        route(&program(0, vec![]), &empty, RoutingOptions::default())
            .unwrap()
            .program
            .qubits(),
        0
    );
}

#[test]
fn directed_routing_retains_nonclifford_phases_and_full_global_factor() {
    let map = CouplingMap::new_directed(3, &[(1, 0), (1, 2)], CouplingLimits::default()).unwrap();
    let mut source = program(
        3,
        vec![
            Gate::H(1),
            Gate::ZPhase {
                qubit: 0,
                phase: RationalPhase::new(3, 4).unwrap(),
            },
            Gate::Cnot {
                control: 0,
                target: 2,
            },
            Gate::XPhase {
                qubit: 2,
                phase: RationalPhase::new(1, 4).unwrap(),
            },
            Gate::Cnot {
                control: 2,
                target: 0,
            },
        ],
    );
    source
        .multiply_scalar(C::omega(1).checked_mul(C::integer(3)).unwrap())
        .unwrap();
    let before = source.clone();
    let limits = EvaluationLimits {
        max_edges: 2048,
        max_entries: 16384,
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
    assert_eq!(source, before);
    assert_native(&report.program, &map);
    assert!(report.direction_reversals > 0);
    assert_eq!(report.program.scalar(), source.scalar());
    assert_eq!(
        report.verification_basis,
        RoutingVerificationBasis::ExactMatrix
    );
    assert_eq!(
        geozx::evaluate(&source.to_graph().unwrap(), limits).unwrap(),
        geozx::evaluate(&report.program.to_graph().unwrap(), limits).unwrap()
    );
}

#[test]
fn a_hundred_thousand_reverse_native_cnots_respect_the_direction_budget() {
    let limits = ProgramLimits {
        max_qubits: 2,
        max_gates: 500_000,
    };
    let source = Program::new(
        2,
        vec![
            Gate::Cnot {
                control: 0,
                target: 1
            };
            100_000
        ],
        limits,
    )
    .unwrap();
    let map = CouplingMap::new_directed(2, &[(1, 0)], CouplingLimits::default()).unwrap();
    let report = route(
        &source,
        &map,
        RoutingOptions {
            limits,
            max_work: 700_000,
            ..unverified()
        },
    )
    .unwrap();
    assert_native(&report.program, &map);
    assert_eq!(report.program.gates().len(), 500_000);
    assert_eq!(report.cnot_after, 100_000);
    assert_eq!(report.direction_reversals, 100_000);
    assert_eq!(report.added_hadamards, 400_000);
    assert_eq!(report.swaps, 0);
    assert_eq!(report.work_consumed, 700_000);
}
