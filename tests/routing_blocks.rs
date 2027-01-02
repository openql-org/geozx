// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{
    Cyclotomic8 as C, Error, RationalPhase as P, circuit::Gate, generate::RandomProgram,
    program::*, rewrite::Verification, routing::*, simplify::*,
};

fn random(qubits: usize, gates: usize, hadamard: f64, seed: u64) -> Program {
    let source = RandomProgram {
        qubits,
        gates,
        hadamard,
        t: 0.3,
        seed,
    };
    source.generate(ProgramLimits::default()).unwrap()
}
fn options() -> RoutingOptions {
    RoutingOptions {
        verification: Verification::NotRequested,
        max_work: 1 << 28,
        ..Default::default()
    }
}
fn path(n: usize) -> Vec<(usize, usize)> {
    (1..n).map(|k| (k - 1, k)).collect()
}
fn native(program: &Program, map: &CouplingMap) -> bool {
    program.gates().iter().all(|gate| match *gate {
        Gate::Cnot { control, target } => map.allows(control, target),
        _ => true,
    })
}
/// The exact matrix as a product of gate matrices.
fn matrix(p: &Program) -> Vec<C> {
    let n = p.qubits();
    let (size, s) = (1 << n, C::inv_sqrt_two());
    let mut m = vec![C::ZERO; size * size];
    for k in 0..size {
        m[k * (size + 1)] = p.scalar_value().unwrap();
    }
    let mut apply = |qubit: usize, control: Option<usize>, u: [[C; 2]; 2]| {
        let bit = |q: usize| 1 << (n - 1 - q);
        let on = |row: usize| control.is_none_or(|c| row & bit(c) != 0);
        for row in (0..size).filter(|&row| row & bit(qubit) == 0 && on(row)) {
            for column in 0..size {
                let (i, j) = (row * size + column, (row + bit(qubit)) * size + column);
                let (a, b) = (m[i], m[j]);
                let sum = |[x, y]: [C; 2]| {
                    let (x, y) = (x.checked_mul(a).unwrap(), y.checked_mul(b).unwrap());
                    x.checked_add(y).unwrap()
                };
                (m[i], m[j]) = (sum(u[0]), sum(u[1]));
            }
        }
    };
    let h = [[s, s], [s, s.checked_neg().unwrap()]];
    let z = |phase| [[C::ONE, C::ZERO], [C::ZERO, C::from_phase(phase).unwrap()]];
    for &gate in p.gates() {
        match gate {
            Gate::H(q) => apply(q, None, h),
            Gate::ZPhase { qubit, phase } => apply(qubit, None, z(phase)),
            Gate::XPhase { qubit, phase } => {
                for u in [h, z(phase), h] {
                    apply(qubit, None, u);
                }
            }
            Gate::Cnot { control, target } => {
                let x = [[C::ZERO, C::ONE], [C::ONE, C::ZERO]];
                apply(target, Some(control), x);
            }
        }
    }
    m
}
#[test]
fn small_programs_keep_their_exact_matrices() {
    let limits = CouplingLimits::default();
    let star = [(0, 1), (0, 2), (0, 3)];
    let square = [(0, 1), (1, 3), (3, 2), (2, 0)];
    let maps = [
        CouplingMap::new(4, &path(4), limits).unwrap(),
        CouplingMap::new(4, &star, limits).unwrap(),
        CouplingMap::new(4, &square, limits).unwrap(),
        CouplingMap::new_directed(4, &path(4), limits).unwrap(),
        CouplingMap::new_directed(4, &square, limits).unwrap(),
    ];
    let mut synthesized = 0;
    for seed in 0..15 {
        let mut source = random(4, 24, [0.0, 0.15, 0.4][seed as usize % 3], seed);
        source
            .multiply_scalar(geozx::Cyclotomic8::omega(3))
            .unwrap();
        let expected = matrix(&source);
        for map in &maps {
            let report = route_blocks(&source, map, options()).unwrap();
            let result = &report.routing.program;
            assert!(native(result, map));
            assert_eq!(matrix(result), expected, "seed {seed}");
            assert_eq!(report.routing.cnot_after, result.cnot_count());
            assert!(result.cnot_count() <= report.cnot_routed);
            assert!(!report.synthesized || report.routing.swaps == 0);
            synthesized += usize::from(report.synthesized);
        }
    }
    assert!(synthesized > 50, "{synthesized}");
}
#[test]
fn one_distant_gate_uses_a_parity_and_not_swaps() {
    for n in 3..8 {
        let map = CouplingMap::new(n, &path(n), CouplingLimits::default()).unwrap();
        let gate = Gate::Cnot {
            control: 0,
            target: n - 1,
        };
        let source = Program::new(n, vec![gate], ProgramLimits::default()).unwrap();
        let report = route_blocks(&source, &map, options()).unwrap();
        assert_eq!(report.blocks, 1);
        assert!(report.routing.cnot_after <= 4 * (n - 2), "{n}: {report:?}");
        let relation = check_equivalence(&source, &report.routing.program, 1 << 24);
        assert_eq!(relation, Ok(Equivalence::Equal));
    }
}
#[test]
fn wide_programs_are_proven_equal() {
    // A grid with four columns, and two components of a path.
    let grid = (0..16).flat_map(|k| {
        let right = (k % 4 < 3).then_some((k, k + 1));
        right.into_iter().chain((k < 12).then_some((k, k + 4)))
    });
    let grid: Vec<_> = grid.collect();
    let map = CouplingMap::new(16, &grid, CouplingLimits::default()).unwrap();
    for (seed, hadamard) in [(1, 0.0), (2, 0.1), (3, 0.3)] {
        let source = random(16, 100, hadamard, seed);
        let report = route_blocks(&source, &map, options()).unwrap();
        assert!(report.synthesized && native(&report.routing.program, &map));
        assert!(report.routing.cnot_after < report.cnot_routed);
        let relation = check_equivalence(&source, &report.routing.program, 1 << 28);
        assert_eq!(relation, Ok(Equivalence::Equal));
    }
}
#[test]
fn components_limits_and_verification_are_checked() {
    let limits = ProgramLimits::default();
    let phase = P::new(1, 4).unwrap();
    let cnot = |control, target| Gate::Cnot { control, target };
    let map = CouplingMap::new(6, &[(0, 1), (1, 2), (3, 4)], CouplingLimits::default()).unwrap();
    let gates = vec![
        cnot(0, 2),
        cnot(4, 3),
        Gate::ZPhase { qubit: 2, phase },
        Gate::XPhase { qubit: 5, phase },
        cnot(0, 2),
        Gate::H(1),
        cnot(2, 1),
    ];
    let source = Program::new(6, gates.clone(), limits).unwrap();
    let exact = RoutingOptions::default();
    let report = route_blocks(&source, &map, exact).unwrap();
    assert!(native(&report.routing.program, &map));
    let basis = report.routing.verification_basis;
    assert_eq!(basis, RoutingVerificationBasis::ExactMatrix);
    let crossing = Program::new(6, vec![cnot(2, 3)], limits).unwrap();
    let error = route_blocks(&crossing, &map, options()).err();
    assert_eq!(error, Some(Error::NoRoute));
    let narrow = CouplingMap::new(5, &path(5), CouplingLimits::default()).unwrap();
    let error = route_blocks(&source, &narrow, options()).err();
    assert_eq!(error, Some(Error::ShapeMismatch));
    // Every smaller budget ends the search with an error.
    let needed = report.routing.work_consumed;
    for part in 0..64 {
        let mut exact = exact;
        exact.max_work = needed * part / 64;
        let error = route_blocks(&source, &map, exact).err();
        assert_eq!(error, Some(Error::RoutingLimit(Some("max_work"))), "{part}");
    }
    let mut enough = exact;
    enough.max_work = needed;
    assert!(route_blocks(&source, &map, enough).is_ok());
    // A program without gates has one empty block.
    let empty = Program::new(6, vec![], limits).unwrap();
    let report = route_blocks(&empty, &map, options()).unwrap();
    assert!(!report.synthesized && report.routing.program == empty);
}
