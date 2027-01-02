// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{diagram::*, numeric::Complex64, program::ProgramLimits, qasm::*, *};
#[path = "fixtures/qiskit_matrices.rs"]
mod fixtures;
const HEADER: &str = "OPENQASM 2.0; include \"qelib1.inc\";";
fn read(body: &str, qubits: usize) -> Result<Diagram> {
    read_qasm2_diagram(
        &format!("{HEADER} qreg q[{qubits}]; {body}"),
        QasmLimits::default(),
        DiagramLimits::default(),
    )
}
#[test]
fn all_supplied_gate_matrices_survive_qasm_parsing_including_global_phase() {
    for reference in fixtures::REFERENCES {
        let mut source = format!("{HEADER} qreg q[{}];", reference.qubits);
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
        let diagram = read_qasm2_diagram(&source, QasmLimits::default(), DiagramLimits::default())
            .unwrap_or_else(|error| panic!("{}: {error}", reference.name));
        diagram.unscaled_graph().validate().unwrap();
        let matrix = diagram
            .evaluate_complex(EvaluationLimits {
                max_edges: 4096,
                max_entries: 1 << 16,
                max_work: 100_000_000,
            })
            .unwrap();
        for (col, expected) in reference.columns.iter().enumerate() {
            for row in 0..1 << reference.qubits {
                let actual = matrix.get(row, col).unwrap();
                assert!(
                    (actual.re - expected[2 * row]).abs() < 1e-11
                        && (actual.im - expected[2 * row + 1]).abs() < 1e-11,
                    "{} ({row},{col}): {actual:?}",
                    reference.name
                );
            }
        }
    }
}
#[test]
fn rotation_periods_and_controlled_phase_use_unwrapped_angles() {
    for name in ["rx", "ry", "rz"] {
        let d = read(&format!("{name}(2*pi) q[0];"), 1).unwrap();
        let m = d.evaluate_complex(EvaluationLimits::default()).unwrap();
        for row in 0..2 {
            for col in 0..2 {
                let v = m.get(row, col).unwrap();
                assert!((v.re - if row == col { -1. } else { 0. }).abs() < 1e-14);
                assert!(v.im.abs() < 1e-14);
            }
        }
    }
    let d = read("rz(pi/3) q[0];", 1).unwrap();
    assert_eq!(d.factor().phase, RationalPhase::new(-1, 6).unwrap());
    let m = d.evaluate_complex(EvaluationLimits::default()).unwrap();
    let angle = std::f64::consts::PI / 6.;
    assert!((m.get(0, 0).unwrap().im + angle.sin()).abs() < 1e-14);
    assert!((m.get(1, 1).unwrap().im - angle.sin()).abs() < 1e-14);
    let cp = read("cu1(pi/3) q[0],q[1];", 2)
        .unwrap()
        .evaluate_complex(EvaluationLimits::default())
        .unwrap();
    for col in 0..4 {
        for row in 0..4 {
            let value = cp.get(row, col).unwrap();
            let a = std::f64::consts::PI / 3.;
            let expected = if col != row {
                Complex64::ZERO
            } else if col == 3 {
                Complex64 {
                    re: a.cos(),
                    im: a.sin(),
                }
            } else {
                Complex64::ONE
            };
            assert!(
                (value.re - expected.re).abs() < 1e-14 && (value.im - expected.im).abs() < 1e-14
            );
        }
    }
    let ccx = read("ccx q[0],q[1],q[2];", 3)
        .unwrap()
        .evaluate(EvaluationLimits::default())
        .unwrap();
    for col in 0..8 {
        for row in 0..8 {
            assert_eq!(
                ccx.get(row, col),
                Some(if row == if col & 6 == 6 { col ^ 1 } else { col } {
                    Cyclotomic8::ONE
                } else {
                    Cyclotomic8::ZERO
                })
            );
        }
    }
}
#[test]
fn primitives_and_register_offsets_preserve_the_declared_convention() {
    let source = "OPENQASM 2.0; qreg a[1]; qreg b[1]; U(pi,0,pi) a[0]; CX a[0],b[0];";
    let m = read_qasm2_diagram(source, QasmLimits::default(), DiagramLimits::default())
        .unwrap()
        .evaluate_complex(EvaluationLimits::default())
        .unwrap();
    // U(pi,0,pi)=X in the declared U3 convention.
    for col in 0..4 {
        for row in 0..4 {
            let flipped = col ^ 2;
            let expected = if flipped & 2 != 0 {
                flipped ^ 1
            } else {
                flipped
            };
            let v = m.get(row, col).unwrap();
            assert!((v.re - if row == expected { 1. } else { 0. }).abs() < 1e-14);
            assert!(v.im.abs() < 1e-14);
        }
    }
    let empty = read_qasm2_diagram(
        "OPENQASM 2.0;",
        QasmLimits::default(),
        DiagramLimits::default(),
    )
    .unwrap();
    assert_eq!(
        empty.evaluate(EvaluationLimits::default()).unwrap().data(),
        &[Cyclotomic8::ONE]
    );
}
#[test]
fn malformed_parameter_lists_and_unsupported_semantics_are_rejected() {
    for body in [
        "u3(pi,0) q[0];",
        "u2(pi) q[0];",
        "cu(pi,0,0) q[0],q[1];",
        "rz(pi/1 6) q[0];",
        "rx(p i) q[0];",
        "u3(pi,,0) q[0];",
        "rz(0.5) q[0];",
        "U(pi,0,0) q[0],q[1];",
        "rx(pi/3 q[0];",
        "u3(pi,0,0) q[0]",
        "mcx;",
        "rz(pi) r;",
        "measure q[0] -> c[0];",
        "reset q[0];",
        "gate custom q { x r; }",
        "rz(pi) q[0],q[1];",
        "h(pi) q[0];",
    ] {
        assert!(read(body, 2).is_err(), "accepted {body}");
    }
    for body in [
        "cx q[0],q[0];",
        "ccx q[0],q[1],q[0];",
        "cswap q[0],q[1],q[1];",
        "mcx q[0],q[0];",
        "rz(pi) q[2];",
    ] {
        assert!(matches!(read(body, 2), Err(Error::InvalidQubit)), "{body}");
    }
    assert!(matches!(
        read_qasm2_diagram(
            "OPENQASM 2.0; qreg q[1]; rz(pi) q[0];",
            QasmLimits::default(),
            DiagramLimits::default()
        ),
        Err(Error::UnsupportedQasm)
    ));
    let program = read_qasm2(
        "OPENQASM 2.0; include \"qelib1.inc\"; qreg q[1]; rz(pi) q[0];",
        QasmLimits::default(),
    )
    .unwrap();
    assert_eq!(program.factor().phase, RationalPhase::new(3, 2).unwrap());
}
#[test]
fn instruction_limits_and_vertex_limits_are_separate_and_inclusive() {
    let source = format!("{HEADER} qreg q[2]; cz q[0],q[1];");
    let limits = QasmLimits {
        program: ProgramLimits {
            max_qubits: 2,
            max_gates: 1,
        },
        ..QasmLimits::default()
    };
    assert_eq!(
        read_qasm2(&source, limits),
        Err(Error::ProgramLimit(Some("max_gates")))
    );
    assert_eq!(
        read_qasm2_diagram(&source, limits, DiagramLimits { max_vertices: 6 })
            .unwrap()
            .unscaled_graph()
            .node_count(),
        6
    );
    assert!(matches!(
        read_qasm2_diagram(&source, limits, DiagramLimits { max_vertices: 5 }),
        Err(Error::ConstructionLimit(Some("max_vertices")))
    ));
    for (limits, name) in [
        (
            QasmLimits {
                max_bytes: 1,
                ..QasmLimits::default()
            },
            "max_bytes",
        ),
        (
            QasmLimits {
                max_tokens: 1,
                ..QasmLimits::default()
            },
            "max_tokens",
        ),
    ] {
        assert!(matches!(
            read_qasm2_diagram(&source, limits, DiagramLimits::default()),
            Err(Error::QasmLimit(Some(n))) if n == name
        ));
    }
    let zero = QasmLimits {
        program: ProgramLimits {
            max_qubits: 1,
            max_gates: 0,
        },
        ..QasmLimits::default()
    };
    assert!(matches!(
        read_qasm2_diagram(&source, zero, DiagramLimits::default()),
        Err(Error::ProgramLimit(Some("max_qubits")))
    ));
    let identity = format!("{HEADER} qreg q[1]; id q[0]; id q[0];");
    assert!(matches!(
        read_qasm2_diagram(&identity, limits, DiagramLimits::default()),
        Err(Error::ProgramLimit(Some("max_gates")))
    ));
}
#[test]
fn one_hundred_thousand_qasm_gates_construct_without_coefficient_expansion() {
    let mut source = format!("{HEADER} qreg q[2];");
    source.push_str(&"cx q[0],q[1];".repeat(100000));
    let limits = QasmLimits {
        max_bytes: source.len(),
        max_tokens: 2_000_000,
        program: ProgramLimits {
            max_qubits: 2,
            max_gates: 100000,
        },
    };
    let diagram = read_qasm2_diagram(
        &source,
        limits,
        DiagramLimits {
            max_vertices: 200004,
        },
    )
    .unwrap();
    assert_eq!(diagram.factor().sqrt2_power, 100000);
    assert_eq!(diagram.unscaled_graph().node_count(), 200004);
    diagram.unscaled_graph().validate().unwrap();
}

#[test]
fn compact_program_aliases_use_the_same_named_gate_definitions() {
    let program = read_qasm2(
        &format!("{HEADER} qreg q[1]; id q[0]; sx q[0]; sxdg q[0]; p(pi/3) q[0];"),
        QasmLimits::default(),
    )
    .unwrap();
    assert_eq!(program.gates().len(), 3);
    let matrix = program
        .to_diagram(DiagramLimits::default())
        .unwrap()
        .evaluate_complex(EvaluationLimits::default())
        .unwrap();
    let a = std::f64::consts::PI / 3.;
    for row in 0..2 {
        for col in 0..2 {
            let value = matrix.get(row, col).unwrap();
            let expected = if row != col {
                Complex64::ZERO
            } else if row == 0 {
                Complex64::ONE
            } else {
                Complex64 {
                    re: a.cos(),
                    im: a.sin(),
                }
            };
            assert!(
                (value.re - expected.re).abs() < 1e-14 && (value.im - expected.im).abs() < 1e-14
            );
        }
    }
}

#[test]
fn qasm2_register_identifiers_reject_capital_initials_and_reserved_tokens() {
    for name in [
        "Q", "_q", "pi", "include", "qreg", "creg", "gate", "opaque", "measure", "reset",
        "barrier", "if",
    ] {
        let source = format!("{HEADER} qreg {name}[1];");
        assert!(
            matches!(
                read_qasm2_diagram(&source, QasmLimits::default(), DiagramLimits::default()),
                Err(Error::QasmSyntax { .. })
            ),
            "accepted {name}"
        );
        assert!(
            matches!(
                read_qasm2(&source, QasmLimits::default()),
                Err(Error::QasmSyntax { .. })
            ),
            "accepted {name}"
        );
    }
}
