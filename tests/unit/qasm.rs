// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::*;
#[test]
fn unknown_internal_instructions_are_never_lowered_as_another_gate() {
    let instruction = Instruction {
        name: "unknown".into(),
        parameters: vec![],
        qubits: vec![],
        condition: None,
        bit: None,
    };
    assert!(matches!(
        operation(&instruction),
        Err(Error::UnsupportedQasm)
    ));
}

#[path = "../fixtures/qiskit_matrices.rs"]
mod fixtures;
#[test]
fn internal_lowering_matches_independent_reference_matrices() {
    use crate::{EvaluationLimits, diagram::DiagramLimits};
    for reference in fixtures::REFERENCES {
        let mut source = format!(
            "OPENQASM 2.0; include \"qelib1.inc\"; qreg q[{}];",
            reference.qubits
        );
        for gate in reference.gates {
            source.push_str(gate.name);
            if !gate.angles.is_empty() {
                source.push('(');
                source.push_str(
                    &gate
                        .angles
                        .iter()
                        .map(|(n, d)| format!("{n}*pi/{d}"))
                        .collect::<Vec<_>>()
                        .join(","),
                );
                source.push(')');
            }
            source.push(' ');
            source.push_str(
                &gate
                    .qubits
                    .iter()
                    .map(|q| format!("q[{q}]"))
                    .collect::<Vec<_>>()
                    .join(","),
            );
            source.push(';');
        }
        let diagram =
            read_qasm2_diagram(&source, QasmLimits::default(), DiagramLimits::default()).unwrap();
        let matrix = diagram
            .evaluate_complex(EvaluationLimits {
                max_edges: 4096,
                max_entries: 1 << 16,
                max_work: 100_000_000,
            })
            .unwrap();
        for (col, expected) in reference.columns.iter().enumerate() {
            for row in 0..1 << reference.qubits {
                let v = matrix.get(row, col).unwrap();
                assert!(
                    (v.re - expected[2 * row]).abs() < 1e-11
                        && (v.im - expected[2 * row + 1]).abs() < 1e-11,
                    "{} ({row},{col})",
                    reference.name
                );
            }
        }
    }
    // Additional spellings not present in the supplied fixture file.
    for (gate, qubits) in [("ccx q[0],q[1],q[2]", 3), ("cu1(pi) q[0],q[1]", 2)] {
        let source = format!("OPENQASM 2.0; include \"qelib1.inc\"; qreg q[{qubits}]; {gate};");
        let matrix = read_qasm2_diagram(&source, QasmLimits::default(), DiagramLimits::default())
            .unwrap()
            .evaluate(EvaluationLimits::default())
            .unwrap();
        for col in 0..1 << qubits {
            for row in 0..1 << qubits {
                let output = if qubits == 3 && col & 6 == 6 {
                    col ^ 1
                } else {
                    col
                };
                let expected = if row != output {
                    C::ZERO
                } else if qubits == 2 && col == 3 {
                    C::integer(-1)
                } else {
                    C::ONE
                };
                assert_eq!(matrix.get(row, col), Some(expected));
            }
        }
    }
}
