// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{circuit::Gate, program::Program, qasm::*, *};
fn p(n: usize) -> Program {
    Program::new(n, vec![], Default::default()).unwrap()
}
#[test]
fn every_clifford_root_is_encoded_as_a_full_phase_sensitive_identity() {
    for root in 0..8 {
        let mut program = p(2);
        program.multiply_scalar(Cyclotomic8::omega(root)).unwrap();
        let text = write_qasm2_with_global_phase(&program, Default::default()).unwrap();
        let output = read_qasm2(&text, Default::default()).unwrap();
        let actual = evaluate(&output.to_graph().unwrap(), Default::default()).unwrap();
        for row in 0..4 {
            for col in 0..4 {
                assert_eq!(
                    actual.get(row, col),
                    Some(if row == col {
                        Cyclotomic8::omega(root)
                    } else {
                        Cyclotomic8::ZERO
                    })
                );
            }
        }
        assert_eq!(output.factor(), GlobalFactor::ONE);
        // (HS)^3 = exp(i pi/4) I, so no eighth root needs a non-Clifford gate.
        assert_eq!(non_clifford(&output), 0, "root {root}");
    }
}
fn non_clifford(program: &Program) -> usize {
    let t = |g: &&Gate| matches!(g, Gate::ZPhase { phase, .. } | Gate::XPhase { phase, .. } if phase.denominator() > 2);
    program.gates().iter().filter(t).count()
}
#[test]
fn arbitrary_rz_global_phases_roundtrip_without_a_new_qasm_extension() {
    for d in [3, 4, 7, 127] {
        let source = format!(
            "OPENQASM 2.0; include \"qelib1.inc\"; qreg q[2]; h q[1]; rz(pi/{d}) q[0]; cx q[0],q[1]; ry(-3*pi/{d}) q[1];"
        );
        let program = read_qasm2(&source, Default::default()).unwrap();
        let text = write_qasm2_with_global_phase(&program, Default::default()).unwrap();
        let output = read_qasm2(&text, Default::default()).unwrap();
        let expected = program
            .to_diagram(Default::default())
            .unwrap()
            .evaluate_complex(Default::default())
            .unwrap();
        let actual = output
            .to_diagram(Default::default())
            .unwrap()
            .evaluate_complex(Default::default())
            .unwrap();
        for (a, b) in expected.data().iter().zip(actual.data()) {
            assert!((a.re - b.re).abs() < 1e-12);
            assert!((a.im - b.im).abs() < 1e-12);
        }
    }
    let mut program = p(1);
    program.multiply_scalar(Cyclotomic8::omega(1)).unwrap();
    program
        .multiply_factor(GlobalFactor {
            sqrt2_power: 0,
            phase: RationalPhase::new(1, i128::MAX / 2 - 2).unwrap(),
        })
        .unwrap();
    // Do not require a common denominator between scalar phase and metadata phase.
    let text = write_qasm2_with_global_phase(&program, Default::default()).unwrap();
    let output = read_qasm2(&text, Default::default()).unwrap();
    // Six gates for the root, and P, X, P, X with X = H P(pi) H for the other phase.
    assert_eq!(output.gates().len(), 14);
}
#[test]
fn magnitudes_zero_width_and_all_output_budgets_are_checked() {
    let mut program = p(1);
    program
        .multiply_factor(GlobalFactor {
            sqrt2_power: 2,
            phase: RationalPhase::ZERO,
        })
        .unwrap();
    program
        .multiply_scalar(Cyclotomic8::new([0, 0, 1, 0], 1))
        .unwrap();
    assert!(write_qasm2_with_global_phase(&program, Default::default()).is_ok());
    for scalar in [
        Cyclotomic8::ZERO,
        Cyclotomic8::integer(2),
        Cyclotomic8::new([1, 1, 0, 0], 0),
    ] {
        let mut program = p(1);
        program.multiply_scalar(scalar).unwrap();
        assert_eq!(
            write_qasm2_with_global_phase(&program, Default::default()),
            Err(Error::UnsupportedQasm)
        );
    }
    let mut program = p(1);
    program
        .multiply_factor(GlobalFactor {
            sqrt2_power: i128::MAX,
            phase: RationalPhase::ZERO,
        })
        .unwrap();
    assert_eq!(
        write_qasm2_with_global_phase(&program, Default::default()),
        Err(Error::UnsupportedQasm)
    );
    let mut program = p(0);
    assert!(write_qasm2_with_global_phase(&program, Default::default()).is_ok());
    program.multiply_scalar(Cyclotomic8::omega(2)).unwrap();
    assert_eq!(
        write_qasm2_with_global_phase(&program, Default::default()),
        Err(Error::UnsupportedQasm)
    );
    let mut program = Program::new(1, vec![Gate::H(0)], Default::default()).unwrap();
    program
        .multiply_factor(GlobalFactor {
            sqrt2_power: 0,
            phase: RationalPhase::new(1, 3).unwrap(),
        })
        .unwrap();
    for max in [0, 3, 4, 8] {
        let mut limits = QasmLimits::default();
        limits.program.max_gates = max;
        assert_eq!(
            write_qasm2_with_global_phase(&program, limits),
            Err(Error::ProgramLimit(Some("max_gates")))
        );
    }
    let mut limits = QasmLimits::default();
    limits.program.max_qubits = 0;
    assert_eq!(
        write_qasm2_with_global_phase(&program, limits),
        Err(Error::ProgramLimit(Some("max_qubits")))
    );
    for (limits, name) in [
        (
            QasmLimits {
                max_bytes: 8,
                ..Default::default()
            },
            "max_bytes",
        ),
        (
            QasmLimits {
                max_tokens: 8,
                ..Default::default()
            },
            "max_tokens",
        ),
    ] {
        assert_eq!(
            write_qasm2_with_global_phase(&program, limits),
            Err(Error::QasmLimit(Some(name)))
        );
    }
    let mut limits = QasmLimits::default();
    limits.program.max_gates = 9;
    assert!(write_qasm2_with_global_phase(&program, limits).is_ok());
}
#[test]
fn quarter_turns_join_the_root_and_can_be_left_out() {
    // exp(i pi/4) exp(-i pi/4) = 1 in the two parts of the scalar needs no gate.
    for (root, numerator, gates) in [(1, 7, 0), (0, 1, 6), (3, 7, 8), (4, 1, 14)] {
        let mut program = p(1);
        // 2^150 does not fit a coefficient, so the phase stays apart from the scalar.
        let phase = RationalPhase::new(numerator, 4).unwrap();
        let factor = GlobalFactor {
            sqrt2_power: 300,
            phase,
        };
        program.multiply_factor(factor).unwrap();
        let small = Cyclotomic8::new([1, 0, 0, 0], 150);
        program.multiply_scalar(small).unwrap();
        assert_eq!(program.factor().phase, phase);
        program.multiply_scalar(Cyclotomic8::omega(root)).unwrap();
        let text = write_qasm2_with_global_phase(&program, Default::default()).unwrap();
        let output = read_qasm2(&text, Default::default()).unwrap();
        assert_eq!(output.gates().len(), gates, "{root} {numerator}");
        assert_eq!(non_clifford(&output), 0);
    }
    let mut program = Program::new(1, vec![Gate::H(0)], Default::default()).unwrap();
    for phase in [(1, 4), (1, 3)] {
        let phase = RationalPhase::new(phase.0, phase.1).unwrap();
        let factor = GlobalFactor {
            sqrt2_power: 0,
            phase,
        };
        program.multiply_factor(factor).unwrap();
        let text = write_qasm2_without_global_phase(&program, Default::default()).unwrap();
        let output = read_qasm2(&text, Default::default()).unwrap();
        assert_eq!(output.gates(), program.gates());
        assert_eq!(output.scalar_value(), Ok(Cyclotomic8::ONE));
    }
    // A phase on no wires can be left out, but a magnitude cannot.
    let mut empty = p(0);
    empty.multiply_scalar(Cyclotomic8::omega(1)).unwrap();
    assert!(write_qasm2_without_global_phase(&empty, Default::default()).is_ok());
    empty.multiply_scalar(Cyclotomic8::integer(2)).unwrap();
    let result = write_qasm2_without_global_phase(&empty, Default::default());
    assert_eq!(result, Err(Error::UnsupportedQasm));
}
