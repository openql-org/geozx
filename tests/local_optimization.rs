// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
#[path = "common/random.rs"]
mod random;
use geozx::{
    circuit::Gate,
    optimization::{circuit_cost, optimize_local},
    program::{Program, ProgramLimits},
    *,
};
use random::Random;
fn program(gates: Vec<Gate>) -> Program {
    Program::new(3, gates, ProgramLimits::default()).unwrap()
}
fn z(q: usize, n: i128, d: i128) -> Gate {
    Gate::ZPhase {
        qubit: q,
        phase: RationalPhase::new(n, d).unwrap(),
    }
}
fn x(q: usize, n: i128, d: i128) -> Gate {
    Gate::XPhase {
        qubit: q,
        phase: RationalPhase::new(n, d).unwrap(),
    }
}
const CX: Gate = Gate::Cnot {
    control: 0,
    target: 1,
};
#[test]
fn exact_identities_cross_disjoint_wires_and_reach_cascaded_cancellations() {
    let source = program(vec![
        CX,
        Gate::H(2),
        Gate::H(0),
        z(0, 1, 3),
        Gate::H(0),
        x(0, -1, 3),
        CX,
    ]);
    let report = optimize_local(&source, Default::default()).unwrap();
    assert_eq!(report.program.gates(), &[Gate::H(2)]);
    assert_eq!(
        (
            report.cancellations,
            report.phase_merges,
            report.basis_changes
        ),
        (1, 1, 1)
    );
    let source = program(vec![
        z(0, -1, 7),
        Gate::H(0),
        x(0, 1, 7),
        Gate::H(0),
        z(1, 0, 1),
        Gate::H(2),
        Gate::H(2),
    ]);
    assert!(
        optimize_local(&source, Default::default())
            .unwrap()
            .program
            .gates()
            .is_empty()
    );
}
#[test]
fn touched_wires_and_cnot_direction_block_invalid_cancellations() {
    for gates in [
        vec![CX, Gate::H(1), CX],
        vec![CX, Gate::H(0), CX],
        vec![
            CX,
            Gate::Cnot {
                control: 1,
                target: 0,
            },
        ],
        vec![Gate::H(0), CX, Gate::H(0)],
        vec![z(0, 1, 4), x(0, 1, 4)],
        vec![z(0, 1, 4), Gate::H(0)],
    ] {
        let source = program(gates);
        assert_eq!(
            optimize_local(&source, Default::default()).unwrap().program,
            source
        );
    }
}
#[test]
fn costs_follow_independent_wire_schedule_and_depth_synchronization() {
    let p = program(vec![
        Gate::H(0),
        Gate::H(0),
        Gate::H(2),
        CX,
        Gate::H(1),
        Gate::Cnot {
            control: 1,
            target: 2,
        },
    ]);
    let cost = circuit_cost(&p);
    assert_eq!((cost.gates, cost.cnots, cost.depth), (6, 2, 5));
    assert_eq!(circuit_cost(&program(vec![])).depth, 0);
    let r = optimize_local(&p, Default::default()).unwrap();
    assert_eq!(r.before, cost);
    assert_eq!((r.after.gates, r.after.cnots, r.after.depth), (4, 2, 3));
}
#[test]
fn seeded_circuits_preserve_independent_reference_matrices() {
    let alphabet = [
        Gate::H(0),
        Gate::H(1),
        z(0, 1, 4),
        z(0, 7, 4),
        x(0, 1, 2),
        x(1, 1, 4),
        z(1, 1, 2),
        CX,
        Gate::Cnot {
            control: 1,
            target: 0,
        },
    ];
    let limits = EvaluationLimits {
        max_edges: 256,
        max_work: 20_000_000,
        ..Default::default()
    };
    let mut random = Random(98317);
    for _ in 0..96 {
        let mut gates = vec![];
        for _ in 0..12 {
            gates.push(alphabet[random.below(alphabet.len())]);
        }
        let source = Program::new(2, gates, Default::default()).unwrap();
        let reduced = optimize_local(&source, Default::default()).unwrap();
        let mut expected = Matrix::new(
            2,
            2,
            (0..16)
                .map(|i| Cyclotomic8::integer(i128::from(i / 4 == i % 4)))
                .collect(),
            limits,
        )
        .unwrap();
        for &gate in source.gates() {
            let single = Program::new(2, vec![gate], Default::default())
                .unwrap()
                .to_graph()
                .unwrap();
            expected = evaluate_reference(&single, limits)
                .unwrap()
                .compose(&expected, limits)
                .unwrap();
        }
        assert_eq!(
            evaluate(&reduced.program.to_graph().unwrap(), limits).unwrap(),
            expected
        );
        assert!(reduced.after.gates <= reduced.before.gates);
        assert_eq!(
            optimize_local(&reduced.program, Default::default())
                .unwrap()
                .program,
            reduced.program
        );
    }
}
#[test]
fn limits_symbolic_phases_full_scalars_and_large_programs() {
    let mut p = program(vec![Gate::H(0), Gate::H(0)]);
    p.multiply_scalar(Cyclotomic8::integer(3)).unwrap();
    p.multiply_factor(GlobalFactor {
        sqrt2_power: 1000,
        phase: RationalPhase::new(1, 7).unwrap(),
    })
    .unwrap();
    let reduced = optimize_local(&p, Default::default()).unwrap().program;
    assert_eq!(reduced.scalar(), p.scalar());
    assert_eq!(reduced.factor(), p.factor());
    for (limits, name) in [
        (
            ProgramLimits {
                max_qubits: 2,
                max_gates: 2,
            },
            "max_qubits",
        ),
        (
            ProgramLimits {
                max_qubits: 3,
                max_gates: 1,
            },
            "max_gates",
        ),
    ] {
        assert_eq!(
            optimize_local(&p, limits),
            Err(Error::ProgramLimit(Some(name)))
        );
    }
    assert!(
        optimize_local(
            &p,
            ProgramLimits {
                max_qubits: 3,
                max_gates: 2
            }
        )
        .is_ok()
    );
    let limits = ProgramLimits {
        max_qubits: 64,
        max_gates: 100_000,
    };
    let p = Program::new(64, vec![Gate::H(63); 100_000], limits).unwrap();
    let r = optimize_local(&p, limits).unwrap();
    assert_eq!(r.cancellations, 50_000);
    assert!(r.program.gates().is_empty());
    let p = program(vec![z(0, 1, i128::MAX / 2), z(0, 1, i128::MAX / 2 - 2)]);
    let before = p.clone();
    assert_eq!(
        optimize_local(&p, Default::default()),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(p, before);
    let p = Program::new(0, vec![], Default::default()).unwrap();
    assert_eq!(optimize_local(&p, Default::default()).unwrap().program, p);
}
