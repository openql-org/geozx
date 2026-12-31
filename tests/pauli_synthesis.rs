// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
#[path = "common/random.rs"]
mod random;
use geozx::{
    EvaluationLimits, GlobalFactor, RationalPhase as P,
    circuit::Gate,
    evaluate,
    numeric::evaluate_complex,
    pauli_synthesis::*,
    program::{Program, ProgramLimits},
    simplify::{Equivalence, check_equivalence},
};
use random::Random;

/// Random H, CNOT, and phases k/denominator, with `odd` percent of non-Clifford phases.
fn random(qubits: usize, gates: usize, odd: usize, denominator: i128, seed: u64) -> Program {
    let mut random = Random(seed);
    let mut result = vec![];
    for _ in 0..gates {
        let qubit = random.below(qubits);
        let phase = if random.below(100) < odd {
            P::new(1 + 2 * random.below(8) as i128, denominator).unwrap()
        } else {
            P::new(1 + random.below(3) as i128, 2).unwrap()
        };
        let target = random.below(qubits);
        result.push(match random.below(4) {
            0 => Gate::H(qubit),
            1 => Gate::ZPhase { qubit, phase },
            2 => Gate::XPhase { qubit, phase },
            _ if target == qubit => Gate::H(qubit),
            _ => Gate::Cnot {
                control: qubit,
                target,
            },
        });
    }
    Program::new(qubits, result, ProgramLimits::default()).unwrap()
}
#[test]
fn small_programs_keep_their_exact_matrices() {
    let limits = EvaluationLimits::default();
    let mut replaced = 0;
    for seed in 0..40 {
        let qubits = 1 + seed as usize % 4;
        let mut source = random(qubits, 25, 40, 4, seed);
        source
            .multiply_scalar(geozx::Cyclotomic8::omega(3))
            .unwrap();
        let report = synthesize_pauli_rotations(&source, Default::default()).unwrap();
        assert!(report.complete);
        replaced += usize::from(report.replaced);
        assert_eq!(report.program.cnot_count(), report.cnot_after);
        assert!(report.cnot_after <= report.cnot_before);
        let matrix = |p: &Program| evaluate(&p.to_graph().unwrap(), limits).unwrap();
        assert_eq!(matrix(&report.program), matrix(&source), "seed {seed}");
    }
    assert!(replaced > 25, "{replaced}");
}
#[test]
fn rational_phases_and_their_global_factor_are_kept() {
    let limits = EvaluationLimits::default();
    for seed in 0..12 {
        let source = random(3, 30, 30, 10, seed);
        let report = synthesize_pauli_rotations(&source, Default::default()).unwrap();
        let matrix = |p: &Program| {
            let diagram = p.to_diagram(Default::default()).unwrap();
            evaluate_complex(&diagram.to_factored_graph().unwrap(), limits).unwrap()
        };
        let (actual, expected) = (matrix(&report.program), matrix(&source));
        for (a, b) in actual.data().iter().zip(expected.data()) {
            assert!((a.re - b.re).hypot(a.im - b.im) < 1e-9, "seed {seed}");
        }
    }
}
/// A rotation about a product of w axes needs at most w - 1 CNOT gates before it, since
/// the final Clifford operator absorbs the gates after it.
#[test]
fn one_long_rotation_uses_one_chain() {
    let ladder = |k| Gate::Cnot {
        control: k,
        target: k + 1,
    };
    let mut gates: Vec<_> = (0..5).map(ladder).collect();
    let phase = P::new(1, 4).unwrap();
    gates.push(Gate::ZPhase { qubit: 5, phase });
    // The remaining operator is the ladder, whose five gates can absorb the rotation.
    let source = Program::new(6, gates.clone(), ProgramLimits::default()).unwrap();
    let report = synthesize_pauli_rotations(&source, Default::default()).unwrap();
    assert_eq!((report.rotations, report.cnot_after), (1, 5));
    // Conjugation by the inverse ladder leaves only the rotation.
    gates.extend((0..5).rev().map(ladder));
    gates.extend(gates.clone().into_iter().take(6));
    gates.extend((0..5).rev().map(ladder));
    let source = Program::new(6, gates, ProgramLimits::default()).unwrap();
    let report = synthesize_pauli_rotations(&source, Default::default()).unwrap();
    assert_eq!((report.rotations, report.cnot_before), (2, 20));
    assert!(report.replaced && report.cnot_after <= 10, "{report:?}");
}
#[test]
fn near_clifford_programs_need_far_fewer_gates() {
    // Eight qubits and 800 gates: a Clifford operator has at most 8 pairs to reduce, and
    // each rotation has at most seven gates.
    for (odd, seed) in [(0, 1), (4, 2), (10, 3)] {
        let source = random(8, 800, odd, 4, seed);
        let options = PauliSynthesisOptions::default();
        let report = synthesize_pauli_rotations(&source, options).unwrap();
        assert!(report.replaced);
        assert!(report.cnot_after < 60 + 4 * report.rotations);
        let relation = check_equivalence(&source, &report.program, 1 << 26).unwrap();
        assert_eq!(relation, Equivalence::Equal);
    }
    // Permutations of wires are restored by swaps.
    let swap = [(0, 1), (1, 0), (0, 1), (1, 2), (2, 1), (1, 2)];
    let mut gates: Vec<_> = swap
        .map(|(control, target)| Gate::Cnot { control, target })
        .to_vec();
    gates.extend([Gate::H(0), Gate::H(1), Gate::H(0), Gate::H(1)]);
    let source = Program::new(3, gates, ProgramLimits::default()).unwrap();
    let report = synthesize_pauli_rotations(&source, Default::default()).unwrap();
    assert_eq!((report.replaced, report.cnot_after), (true, 6));
    let relation = check_equivalence(&source, &report.program, 1 << 20).unwrap();
    assert_eq!(relation, Equivalence::Equal);
}
#[test]
fn exhausted_limits_and_larger_results_return_the_source() {
    let source = random(4, 200, 10, 4, 9);
    let mut complete = [0; 2];
    for exponent in 0..24 {
        let options = PauliSynthesisOptions {
            max_work: 1 << exponent,
            window: exponent % 4,
            ..Default::default()
        };
        let report = synthesize_pauli_rotations(&source, options).unwrap();
        complete[usize::from(report.complete)] += 1;
        if !report.complete {
            assert_eq!(report.program, source);
        }
        let relation = check_equivalence(&source, &report.program, 1 << 24).unwrap();
        assert_eq!(relation, Equivalence::Equal);
    }
    assert!(complete.iter().all(|&n| n > 0));
    // Every smaller gate limit ends the synthesis at some stage.
    let mut full = PauliSynthesisOptions::default();
    let needed = synthesize_pauli_rotations(&source, full).unwrap();
    assert!(needed.replaced);
    for max_gates in 0..needed.program.gates().len() {
        full.limits.max_gates = max_gates;
        let report = synthesize_pauli_rotations(&source, full).unwrap();
        assert!(!report.complete && report.program == source);
    }
    // One gate cannot be improved.
    let source = Program::new(1, vec![Gate::H(0)], ProgramLimits::default()).unwrap();
    let report = synthesize_pauli_rotations(&source, Default::default()).unwrap();
    assert!(report.complete && !report.replaced);
    assert_eq!(report.program.factor(), GlobalFactor::ONE);
}
