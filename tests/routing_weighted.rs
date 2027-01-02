// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{
    circuit::Gate,
    program::{Program, ProgramLimits},
    rewrite::Verification,
    routing::*,
    *,
};
fn p(n: usize, gates: Vec<Gate>) -> Program {
    Program::new(n, gates, Default::default()).unwrap()
}
fn options(policy: PlacementPolicy) -> WeightedRoutingOptions {
    WeightedRoutingOptions {
        placement: policy,
        routing: RoutingOptions {
            verification: Verification::NotRequested,
            ..Default::default()
        },
    }
}
fn cx(a: usize, b: usize) -> Gate {
    Gate::Cnot {
        control: a,
        target: b,
    }
}
// An independent H-matrix and CNOT bit-action oracle, including all basis columns.
fn column(p: &Program, input: usize) -> Vec<Cyclotomic8> {
    let n = p.qubits();
    let mut v = vec![Cyclotomic8::ZERO; 1 << n];
    v[input] = p.scalar_value().unwrap();
    for &g in p.gates() {
        match g {
            Gate::H(q) => {
                let bit = 1 << (n - 1 - q);
                for i in 0..1 << n {
                    if i & bit == 0 {
                        let (a, b) = (v[i], v[i | bit]);
                        v[i] = a
                            .checked_add(b)
                            .unwrap()
                            .checked_mul(Cyclotomic8::inv_sqrt_two())
                            .unwrap();
                        v[i | bit] = a
                            .checked_sub(b)
                            .unwrap()
                            .checked_mul(Cyclotomic8::inv_sqrt_two())
                            .unwrap();
                    }
                }
            }
            Gate::Cnot { control, target } => {
                let c = 1 << (n - 1 - control);
                let t = 1 << (n - 1 - target);
                for i in 0..1 << n {
                    if i & c != 0 && i & t == 0 {
                        v.swap(i, i | t);
                    }
                }
            }
            _ => panic!("H/CNOT oracle domain"),
        }
    }
    v
}
fn directed_cost(arcs: &[(usize, usize, u64)], h: u64, a: usize, b: usize) -> Option<u128> {
    arcs.iter()
        .filter_map(|&(x, y, c)| {
            if (x, y) == (a, b) {
                Some(c as u128)
            } else if (x, y) == (b, a) {
                Some(c as u128 + 4 * h as u128)
            } else {
                None
            }
        })
        .min()
}
// Enumerate simple paths independently; the final edge is a CNOT, not a SWAP.
fn best_cost(n: usize, arcs: &[(usize, usize, u64)], h: u64, a: usize, b: usize) -> Option<u128> {
    fn visit(
        n: usize,
        arcs: &[(usize, usize, u64)],
        h: u64,
        a: usize,
        b: usize,
        visited: usize,
    ) -> Option<u128> {
        let mut best = directed_cost(arcs, h, a, b);
        for c in 0..n {
            if c == b || visited & (1 << c) != 0 {
                continue;
            }
            if let (Some(ab), Some(ba), Some(rest)) = (
                directed_cost(arcs, h, a, c),
                directed_cost(arcs, h, c, a),
                visit(n, arcs, h, c, b, visited | (1 << c)),
            ) {
                let cost = 2 * (2 * ab.min(ba) + ab.max(ba)) + rest;
                best = Some(best.map_or(cost, |x| x.min(cost)));
            }
        }
        best
    }
    visit(n, arcs, h, a, b, 1 << a)
}
#[test]
fn directed_weighted_search_matches_exhaustive_paths_and_basis_matrices() {
    let pairs: Vec<_> = (0..3)
        .flat_map(|a| (0..3).filter(move |&b| a != b).map(move |b| (a, b)))
        .collect();
    for mask in 0..64usize {
        let arcs: Vec<_> = pairs
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(i, &(a, b))| (a, b, ((mask + i * 3) % 9) as u64))
            .collect();
        let h = (mask % 3) as u64;
        let map = WeightedCouplingMap::new_directed(3, &arcs, h, Default::default()).unwrap();
        for &(a, b) in &pairs {
            let source = p(3, vec![cx(a, b)]);
            let result = route_weighted(&source, &map, options(PlacementPolicy::RestoreEachGate));
            let Some(expected) = best_cost(3, &arcs, h, a, b) else {
                assert!(matches!(result, Err(Error::NoRoute)));
                continue;
            };
            let report = result.unwrap();
            assert_eq!(report.native_cost, expected);
            let mut independent_cost = 0;
            for &gate in report.routing.program.gates() {
                match gate {
                    Gate::Cnot { control, target } => {
                        assert!(map.coupling().allows(control, target));
                        independent_cost += arcs
                            .iter()
                            .find(|&&(a, b, _)| (a, b) == (control, target))
                            .unwrap()
                            .2 as u128;
                    }
                    Gate::H(_) => independent_cost += h as u128,
                    _ => unreachable!(),
                }
            }
            assert_eq!(report.native_cost, independent_cost);
            assert_eq!(
                report.routing.swaps,
                report.movement_swaps + report.restoration_swaps
            );
            assert_eq!(report.placement_before_restore, vec![0, 1, 2]);
            for input in 0..8 {
                assert_eq!(
                    column(&report.routing.program, input),
                    column(&source, input)
                );
            }
        }
    }
}
#[test]
fn longer_paths_beat_expensive_direct_arcs_and_duplicates_are_deterministic() {
    let edges = [(0, 3, 100), (0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 1, 9)];
    let map = WeightedCouplingMap::new(4, &edges, 2, Default::default()).unwrap();
    let source = p(4, vec![cx(0, 3)]);
    let report = route_weighted(&source, &map, options(PlacementPolicy::RestoreEachGate)).unwrap();
    assert_eq!((report.native_cost, report.routing.cnot_after), (13, 13));
    assert_eq!(map.hadamard_cost(), 2);
    assert_eq!(map.native_cnot_cost(1, 0), Some(1));
    assert_eq!(map.native_cnot_cost(0, 0), None);
    let mut reversed = edges;
    reversed.reverse();
    let same = WeightedCouplingMap::new(4, &reversed, 2, Default::default()).unwrap();
    assert_eq!(map, same);
    assert_eq!(
        route_weighted(&source, &same, options(PlacementPolicy::RestoreEachGate))
            .unwrap()
            .routing
            .program,
        report.routing.program
    );
    let map = WeightedCouplingMap::new_directed(2, &[(0, 1, 10), (1, 0, 1)], 1, Default::default())
        .unwrap();
    let report = route_weighted(
        &p(2, vec![cx(0, 1)]),
        &map,
        options(PlacementPolicy::RestoreEachGate),
    )
    .unwrap();
    assert_eq!(
        (
            report.native_cost,
            report.routing.direction_reversals,
            report.routing.added_hadamards
        ),
        (5, 1, 4)
    );
}
#[test]
fn persistent_placement_reuses_moves_and_restores_entangled_spectators() {
    let chain =
        WeightedCouplingMap::new(4, &[(0, 1, 1), (1, 2, 1), (2, 3, 1)], 0, Default::default())
            .unwrap();
    let single = p(4, vec![cx(0, 3)]);
    let routed = route_weighted(&single, &chain, options(PlacementPolicy::RestoreAtEnd)).unwrap();
    assert_eq!(routed.movement_swaps, 2);
    for input in 0..16 {
        assert_eq!(
            column(&routed.routing.program, input),
            column(&single, input)
        );
    }
    let map = WeightedCouplingMap::new(3, &[(0, 1, 1), (1, 2, 1)], 1, Default::default()).unwrap();
    let source = p(3, vec![cx(0, 2); 20]);
    let old = route_weighted(&source, &map, options(PlacementPolicy::RestoreEachGate)).unwrap();
    let new = route_weighted(&source, &map, options(PlacementPolicy::RestoreAtEnd)).unwrap();
    assert_eq!((old.routing.cnot_after, new.routing.cnot_after), (140, 26));
    assert_eq!((new.movement_swaps, new.restoration_swaps), (1, 1));
    assert_eq!(new.placement_before_restore, vec![1, 0, 2]);
    for input in 0..8 {
        assert_eq!(column(&new.routing.program, input), column(&source, input));
    }
    let source = p(
        3,
        vec![
            cx(0, 2),
            Gate::H(0),
            cx(1, 2),
            Gate::H(1),
            cx(2, 0),
            cx(1, 0),
            cx(0, 2),
        ],
    );
    let report = route_weighted(&source, &map, options(PlacementPolicy::RestoreAtEnd)).unwrap();
    for input in 0..8 {
        assert_eq!(
            column(&report.routing.program, input),
            column(&source, input)
        );
    }
}
#[test]
fn mixed_gates_full_global_factors_and_both_policies_have_exact_equality() {
    let source=geozx::qasm::read_qasm2("OPENQASM 2.0; include \"qelib1.inc\"; qreg q[3]; rz(pi/4) q[0]; cx q[0],q[2]; h q[0]; u1(pi/4) q[1]; rx(pi/2) q[0]; cx q[1],q[0]; cx q[2],q[1];",Default::default()).unwrap();
    let mut source = source;
    source.multiply_scalar(Cyclotomic8::integer(3)).unwrap();
    let map = WeightedCouplingMap::new_directed(3, &[(1, 0, 1), (1, 2, 2)], 1, Default::default())
        .unwrap();
    for policy in [
        PlacementPolicy::RestoreAtEnd,
        PlacementPolicy::RestoreEachGate,
    ] {
        let report = route_weighted(
            &source,
            &map,
            WeightedRoutingOptions {
                placement: policy,
                routing: RoutingOptions {
                    verification: Verification::Exact(EvaluationLimits {
                        max_edges: 2048,
                        ..Default::default()
                    }),
                    ..Default::default()
                },
            },
        )
        .unwrap();
        assert_eq!(
            report.routing.verification_basis,
            RoutingVerificationBasis::ExactMatrixWithSharedFactor
        );
        assert_eq!(report.routing.program.factor(), source.factor());
        assert_eq!(report.routing.program.scalar(), source.scalar());
    }
}
#[test]
fn shape_resource_cost_boundaries_and_failures_are_explicit() {
    assert_eq!(
        WeightedRoutingOptions::default().placement,
        PlacementPolicy::RestoreAtEnd
    );
    assert!(matches!(
        WeightedCouplingMap::new(2, &[(0, 0, 1)], 0, Default::default()),
        Err(Error::InvalidQubit)
    ));
    assert!(matches!(
        WeightedCouplingMap::new_directed(2, &[(0, 2, 1)], 0, Default::default()),
        Err(Error::InvalidQubit)
    ));
    for (limits, name) in [
        (
            CouplingLimits {
                max_qubits: 1,
                max_edges: 2,
            },
            "max_qubits",
        ),
        (
            CouplingLimits {
                max_qubits: 2,
                max_edges: 0,
            },
            "max_edges",
        ),
    ] {
        assert!(matches!(
            WeightedCouplingMap::new(2, &[(0, 1, 0)], 0, limits),
            Err(Error::RoutingLimit(Some(n))) if n == name
        ));
    }
    let map =
        WeightedCouplingMap::new_directed(2, &[(1, 0, u64::MAX)], u64::MAX, Default::default())
            .unwrap();
    let source = p(2, vec![cx(0, 1)]);
    assert_eq!(map.logical_cnot_cost(0, 1), Ok(5 * u64::MAX as u128));
    assert_eq!(map.logical_cnot_cost(0, 0), Err(Error::NoRoute));
    assert_eq!(map.logical_cnot_cost(0, 99), Err(Error::NoRoute));
    assert_eq!(map.program_cost(&source), Err(Error::NoRoute));
    assert_eq!(map.program_cost(&p(1, vec![])), Err(Error::ShapeMismatch));
    let r = route_weighted(&source, &map, options(PlacementPolicy::RestoreAtEnd)).unwrap();
    assert_eq!(r.native_cost, 5 * u64::MAX as u128);
    let map = WeightedCouplingMap::new(3, &[(0, 1, 1), (1, 2, 1)], 0, Default::default()).unwrap();
    assert!(matches!(
        route_weighted(&source, &map, Default::default()),
        Err(Error::ShapeMismatch)
    ));
    let source = p(3, vec![cx(0, 2)]);
    let before = source.clone();
    let r = route_weighted(&source, &map, options(PlacementPolicy::RestoreAtEnd)).unwrap();
    let work = r.routing.work_consumed;
    for budget in [0, work - 1] {
        let mut o = options(PlacementPolicy::RestoreAtEnd);
        o.routing.max_work = budget;
        assert!(matches!(
            route_weighted(&source, &map, o),
            Err(Error::RoutingLimit(Some("max_work")))
        ));
    }
    let mut o = options(PlacementPolicy::RestoreAtEnd);
    o.routing.max_work = work;
    assert!(route_weighted(&source, &map, o).is_ok());
    for (limits, name) in [
        (
            ProgramLimits {
                max_qubits: 2,
                max_gates: 100,
            },
            "max_qubits",
        ),
        (
            ProgramLimits {
                max_qubits: 3,
                max_gates: 0,
            },
            "max_gates",
        ),
        (
            ProgramLimits {
                max_qubits: 3,
                max_gates: 6,
            },
            "max_gates",
        ),
    ] {
        let mut o = options(PlacementPolicy::RestoreAtEnd);
        o.routing.limits = limits;
        assert!(matches!(
            route_weighted(&source, &map, o),
            Err(Error::ProgramLimit(Some(n))) if n == name
        ));
    }
    assert_eq!(source, before);
    let map = WeightedCouplingMap::new(0, &[], 0, Default::default()).unwrap();
    assert!(
        route_weighted(&p(0, vec![]), &map, Default::default())
            .unwrap()
            .routing
            .program
            .gates()
            .is_empty()
    );
}

#[test]
fn stale_dijkstra_entries_do_not_connect_disconnected_components() {
    let map = WeightedCouplingMap::new(
        4,
        &[(0, 2, 100), (1, 2, 1), (0, 1, 0)],
        0,
        Default::default(),
    )
    .unwrap();
    assert!(matches!(
        route_weighted(
            &p(4, vec![cx(3, 2)]),
            &map,
            options(PlacementPolicy::RestoreEachGate)
        ),
        Err(Error::NoRoute)
    ));
}
