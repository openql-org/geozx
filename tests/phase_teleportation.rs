// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
#[path = "common/random.rs"]
mod random;
use geozx::{
    Cyclotomic8 as C, RationalPhase as P,
    circuit::Gate,
    phase_teleportation::*,
    program::{Program, ProgramLimits},
    rewrite::{SemanticVerification, StopReason, Verification},
    *,
};
use random::Random;

fn p(n: i128, d: i128) -> P {
    P::new(n, d).unwrap()
}

fn teleport(program: &Program, verification: Verification) -> TeleportationReport {
    let options = TeleportationOptions {
        verification,
        ..Default::default()
    };
    teleport_phases(program, options).unwrap()
}
fn program(qubits: usize, gates: Vec<Gate>) -> Program {
    Program::new(qubits, gates, ProgramLimits::default()).unwrap()
}
fn z(qubit: usize, phase: P) -> Gate {
    Gate::ZPhase { qubit, phase }
}
fn cx(control: usize, target: usize) -> Gate {
    Gate::Cnot { control, target }
}
#[test]
fn teleportation_preserves_random_programs_with_their_global_phase() {
    let exact = Verification::Exact(EvaluationLimits {
        max_edges: 4096,
        max_work: 50_000_000,
        ..Default::default()
    });
    let mut random = Random(0x0123_4567_89ab_cdef);
    let mut saved = 0;
    for case in 0..150 {
        let n = 1 + case % 3;
        let gates = (0..8 + case % 25)
            .map(|_| {
                let q = random.below(n);
                let phase = p(1 + random.below(7) as i128, 4);
                match random.below(6) {
                    0 => Gate::H(q),
                    1 | 2 if n > 1 => cx(q, (q + 1 + random.below(n - 1)) % n),
                    3 => Gate::XPhase { qubit: q, phase },
                    _ => z(q, phase),
                }
            })
            .collect();
        let mut source = program(n, gates);
        source.multiply_scalar(C::new([1, 2, 0, -1], 1)).unwrap();
        // Exact verification compares complete matrices, including the scalar.
        let report = teleport(&source, exact);
        assert_eq!(report.semantics, SemanticVerification::Exact);
        assert_eq!(report.stop, StopReason::NoMatch);
        assert!(report.non_clifford_after <= report.non_clifford_before);
        assert!(report.program.gates().len() <= source.gates().len());
        saved += report.non_clifford_before - report.non_clifford_after;
        let clifford = |p: &Program| {
            let fixed = |g: &&Gate| matches!(g, Gate::H(_) | Gate::Cnot { .. });
            p.gates().iter().filter(fixed).copied().collect::<Vec<_>>()
        };
        assert_eq!(clifford(&report.program), clifford(&source));
    }
    assert!(saved > 100, "{saved}");
}
#[test]
fn phases_merge_across_hadamards_that_split_phase_blocks() {
    // The middle gates commute with Z on wire 0 but contain H on both wires.
    let conjugated = [Gate::H(1), cx(0, 1), Gate::H(1)];
    let mut gates = vec![z(0, p(1, 5))];
    gates.extend(conjugated);
    gates.push(z(0, p(1, 7)));
    let report = teleport(&program(2, gates), Verification::NotRequested);
    assert_eq!(
        (report.non_clifford_before, report.non_clifford_after),
        (2, 1)
    );
    assert_eq!(report.program.gates()[0], z(0, p(12, 35)));
    assert_eq!(report.semantics, SemanticVerification::NotRequested);

    // X P(a) X = exp(i pi a) P(-a): opposite signs give a global phase.
    let x = Gate::XPhase {
        qubit: 0,
        phase: p(1, 1),
    };
    let report = teleport(
        &program(1, vec![z(0, p(1, 5)), x, z(0, p(1, 5)), x]),
        Verification::NotRequested,
    );
    assert_eq!(report.program.gates(), [x, x]);
    assert_eq!(report.program.factor().phase, p(1, 5));

    // A phase on a prepared basis state is not observable, but this program has no
    // preparation: an isolated T gate must stay.
    let single = program(1, vec![z(0, p(1, 4))]);
    let report = teleport(&single, Verification::Exact(EvaluationLimits::default()));
    assert_eq!(report.program, single);
}
#[test]
fn a_doubled_toffoli_loses_every_t_gate() {
    let t = |q| z(q, p(1, 4));
    let td = |q| z(q, p(7, 4));
    let toffoli = [
        Gate::H(2),
        cx(1, 2),
        td(2),
        cx(0, 2),
        t(2),
        cx(1, 2),
        td(2),
        cx(0, 2),
        t(1),
        t(2),
        Gate::H(2),
        cx(0, 1),
        t(0),
        td(1),
        cx(0, 1),
    ];
    let one = program(3, toffoli.to_vec());
    let exact = Verification::Exact(EvaluationLimits::default());
    let report = teleport(&one, exact);
    assert_eq!(
        (report.non_clifford_before, report.non_clifford_after),
        (7, 7)
    );
    // Toffoli is an involution, so fourteen T gates act as the identity.
    let two = program(3, [toffoli, toffoli].concat());
    let report = teleport(&two, exact);
    assert_eq!(
        (report.non_clifford_before, report.non_clifford_after),
        (14, 0)
    );
    assert_eq!(report.semantics, SemanticVerification::Exact);
}
#[test]
fn teleportation_errors_are_typed() {
    let source = program(1, vec![z(0, p(1, 4)), z(0, p(1, 4))]);
    let run = |options| teleport_phases(&source, options).map(|_| ());
    let base = TeleportationOptions::default();
    assert_eq!(run(base), Ok(()));
    let with = |max_work, max_gates| TeleportationOptions {
        max_work,
        limits: ProgramLimits {
            max_gates,
            ..Default::default()
        },
        ..base
    };
    assert_eq!(
        run(with(1, 9)),
        Err(Error::GraphLikeLimit(Some("max_work")))
    );
    assert_eq!(
        run(with(1000, 0)),
        Err(Error::ProgramLimit(Some("max_gates")))
    );
    let symbolic = program(1, vec![z(0, p(1, 3)), z(0, p(1, 3))]);
    let result = teleport_phases(&symbolic, base).map(|_| ());
    assert_eq!(result, Err(Error::UnsupportedPhase));
}
