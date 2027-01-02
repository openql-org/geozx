// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{circuit::Gate, program::*, qasm::*, *};
const HEADER: &str = "OPENQASM 2.0; include \"qelib1.inc\";";
#[test]
fn parser_writer_cover_supported_gates_registers_and_exact_rational_angles() {
    let source = format!(
        "{HEADER} /* comment */ qreg a[2]; qreg b[1]; // another comment\n h a[0]; x b[0]; z a[1]; s a[0]; sdg a[0]; t b[0]; tdg a[1]; u1(-3*pi/4) a[0]; u1(+pi/2) b[0]; cx a[0],b[0]; CX a[1],a[0]; cz a[0],a[1]; swap a[1],b[0]; u1(0.0) b[0];"
    );
    let program = read_qasm2(&source, QasmLimits::default()).unwrap();
    assert_eq!(program.qubits(), 3);
    let output = write_qasm2(&program, QasmLimits::default()).unwrap();
    let roundtrip = read_qasm2(&output, QasmLimits::default()).unwrap();
    assert_eq!(
        evaluate(&program.to_graph().unwrap(), EvaluationLimits::default()).unwrap(),
        evaluate(&roundtrip.to_graph().unwrap(), EvaluationLimits::default()).unwrap()
    );
    let general = read_qasm2(
        &format!("{HEADER} qreg q[1]; u1(pi/3) q[0];"),
        QasmLimits::default(),
    )
    .unwrap();
    assert_eq!(general.t_count(), None);
    assert_eq!(
        read_qasm2(
            &write_qasm2(&general, QasmLimits::default()).unwrap(),
            QasmLimits::default()
        )
        .unwrap(),
        general
    );
    assert!(
        read_qasm2("OPENQASM 2.0;", QasmLimits::default())
            .unwrap()
            .gates()
            .is_empty()
    );
    let builtin = read_qasm2(
        "OPENQASM 2.0; qreg q[2]; CX q[0],q[1];",
        QasmLimits::default(),
    )
    .unwrap();
    assert_eq!(
        builtin.gates(),
        &[Gate::Cnot {
            control: 0,
            target: 1
        }]
    );
}
#[test]
fn parsed_bit_order_and_register_offsets_match_the_truth_table() {
    let p = read_qasm2(
        &format!("{HEADER} qreg a[1]; qreg b[2]; x a[0]; cx a[0],b[1];"),
        QasmLimits::default(),
    )
    .unwrap();
    let m = evaluate(&p.to_graph().unwrap(), EvaluationLimits::default()).unwrap();
    for col in 0..8 {
        let word = col ^ 4;
        let expected = if word & 4 != 0 { word ^ 1 } else { word };
        for row in 0..8 {
            assert_eq!(
                m.get(row, col),
                Some(if row == expected {
                    Cyclotomic8::ONE
                } else {
                    Cyclotomic8::ZERO
                })
            );
        }
    }
}
#[test]
fn unsupported_semantics_and_invalid_syntax_are_never_silently_accepted() {
    for body in [
        "include \"other.inc\";",
        "qreg q[1]; opaque unknown q;",
        "qreg q[1]; measure q[0] -> c[0];",
        "creg c[1];",
        "qreg q[1]; reset q[0];",
        "qreg q[1]; u1(1.5) q[0];",
        "qreg q[1]; u1(1/pi) q[0];",
        "qreg q[1]; u1(pi*pi) q[0];",
        "qreg q[1]; u1(pi+1) q[0];",
        "qreg q[1]; u1(sin(pi)) q[0];",
        "gate g a { measure a; }",
        "gate g a { g a; }",
    ] {
        assert!(matches!(
            read_qasm2(&format!("{HEADER} {body}"), QasmLimits::default()),
            Err(Error::UnsupportedQasm)
        ));
    }
    for source in [
        "",
        "OPENQASM 3.0;",
        "OPENQASM 2.0; /*",
        "OPENQASM 2.0; include \"bad;",
        "OPENQASM 2.0; @",
        "OPENQASM 2.0; include \"a\\b\";",
        "OPENQASM 2.0;;",
    ] {
        assert!(matches!(
            read_qasm2(source, QasmLimits::default()),
            Err(Error::QasmSyntax { .. })
        ));
    }
    for body in [
        "qreg q[0];",
        "qreg q[1.5];",
        "qreg q[1]; h q[0.5];",
        "qreg q[1]; qreg q[1];",
        "qreg 3[1];",
        "qreg q;",
        "qreg q[1]; h q[0]",
        "qreg q[2]; qreg r[3]; cx q,r;",
        "qreg q[1]; h r;",
        "qreg q[1]; h(pi) q[0];",
        "qreg q[1]; barrier(pi) q;",
        "qreg q[1]; u1((pi) q[0];",
        "qreg q[1]; u1(pi*) q[0];",
        "qreg q[1]; u1(pi(2)) q[0];",
        "qreg q[1]; u1((pi(2))) q[0];",
        "qreg q[1]; u1(pi)) q[0];",
        "gate {}",
        "gate h a {}",
        "gate pi a {}",
        "gate g a {} gate g a {}",
        "gate g a,a {}",
        "gate g a[0] {}",
        "gate g a { h a }",
        "gate g a { ; }",
        "gate g a { h a[0]; }",
        "qreg q(1);",
        "gate g a { h b; }",
        "gate g(t) a { u1(t*) a; }",
        "gate g(t) a {} qreg q[1]; g q[0];",
        "gate g a { h a;",
        "qreg q[1]; h other[0];",
        "qreg q[1]; h q[-1];",
        "qreg q[1]; h q[0],q[0];",
        "qreg q[1]; u1 pi q[0];",
        "qreg q[1]; u1(pi q[0];",
    ] {
        assert!(matches!(
            read_qasm2(&format!("{HEADER} {body}"), QasmLimits::default()),
            Err(Error::QasmSyntax { .. })
        ));
    }
    assert_eq!(
        read_qasm2(
            &format!("{HEADER} qreg q[1]; x q[1];"),
            QasmLimits::default()
        ),
        Err(Error::InvalidQubit)
    );
    assert_eq!(
        read_qasm2(
            &format!("{HEADER} qreg q[1]; cx q[0],q[0];"),
            QasmLimits::default()
        ),
        Err(Error::InvalidQubit)
    );
    assert_eq!(
        read_qasm2("OPENQASM 2.0; qreg q[1]; h q[0];", QasmLimits::default()),
        Err(Error::UnsupportedQasm)
    );
}
#[test]
fn limits_and_unrepresentable_global_scalars_are_explicit() {
    let source = format!("{HEADER} qreg q[2]; swap q[0],q[1];");
    for (limits, name) in [
        (
            QasmLimits {
                max_bytes: 0,
                ..QasmLimits::default()
            },
            "max_bytes",
        ),
        (
            QasmLimits {
                max_tokens: 0,
                ..QasmLimits::default()
            },
            "max_tokens",
        ),
    ] {
        assert_eq!(
            read_qasm2(&source, limits),
            Err(Error::QasmLimit(Some(name)))
        );
    }
    assert_eq!(
        read_qasm2(
            &source,
            QasmLimits {
                program: ProgramLimits {
                    max_qubits: 1,
                    max_gates: 3
                },
                ..QasmLimits::default()
            }
        ),
        Err(Error::ProgramLimit(Some("max_qubits")))
    );
    assert_eq!(
        read_qasm2(
            &source,
            QasmLimits {
                program: ProgramLimits {
                    max_qubits: 2,
                    max_gates: 2
                },
                ..QasmLimits::default()
            }
        ),
        Err(Error::ProgramLimit(Some("max_gates")))
    );
    let mut program = read_qasm2(&source, QasmLimits::default()).unwrap();
    for (limits, name) in [
        (
            QasmLimits {
                max_bytes: 0,
                ..QasmLimits::default()
            },
            "max_bytes",
        ),
        (
            QasmLimits {
                max_tokens: 0,
                ..QasmLimits::default()
            },
            "max_tokens",
        ),
    ] {
        assert_eq!(
            write_qasm2(&program, limits),
            Err(Error::QasmLimit(Some(name)))
        );
    }
    for (program_limits, name) in [
        (
            ProgramLimits {
                max_qubits: 1,
                max_gates: 3,
            },
            "max_qubits",
        ),
        (
            ProgramLimits {
                max_qubits: 2,
                max_gates: 2,
            },
            "max_gates",
        ),
    ] {
        assert_eq!(
            write_qasm2(
                &program,
                QasmLimits {
                    program: program_limits,
                    ..QasmLimits::default()
                }
            ),
            Err(Error::ProgramLimit(Some(name)))
        );
    }
    program.multiply_scalar(Cyclotomic8::omega(1)).unwrap();
    assert_eq!(
        write_qasm2(&program, QasmLimits::default()),
        Err(Error::UnsupportedQasm)
    );
    let empty = Program::new(0, vec![], ProgramLimits::default()).unwrap();
    assert_eq!(
        read_qasm2(
            &write_qasm2(&empty, QasmLimits::default()).unwrap(),
            QasmLimits::default()
        )
        .unwrap(),
        empty
    );
}

#[test]
fn expanded_gates_and_output_declarations_obey_inclusive_limits() {
    for (body, max_gates) in [("x q[0];", 0), ("cx q[0],q[1];", 0), ("cz q[0],q[1];", 1)] {
        assert_eq!(
            read_qasm2(
                &format!("{HEADER} qreg q[2]; {body}"),
                QasmLimits {
                    program: ProgramLimits {
                        max_qubits: 2,
                        max_gates
                    },
                    ..QasmLimits::default()
                }
            ),
            Err(Error::ProgramLimit(Some("max_gates")))
        );
    }
    let p = Program::new(1, vec![], ProgramLimits::default()).unwrap();
    let header = "OPENQASM 2.0;\ninclude \"qelib1.inc\";\n";
    assert_eq!(
        write_qasm2(
            &p,
            QasmLimits {
                max_bytes: header.len(),
                ..QasmLimits::default()
            }
        ),
        Err(Error::QasmLimit(Some("max_bytes")))
    );
    let full = write_qasm2(&p, QasmLimits::default()).unwrap();
    assert_eq!(
        write_qasm2(
            &p,
            QasmLimits {
                max_bytes: full.len(),
                ..QasmLimits::default()
            }
        )
        .unwrap(),
        full
    );
    assert_eq!(
        write_qasm2(
            &p,
            QasmLimits {
                max_bytes: full.len() - 1,
                ..QasmLimits::default()
            }
        ),
        Err(Error::QasmLimit(Some("max_bytes")))
    );
}

#[test]
fn separated_angle_tokens_are_not_reinterpreted_as_another_literal() {
    for expression in ["pi/1 6", "p i", "1 2*pi", "p/**/i", "pi/1/**/6", "pi/1\n6"] {
        assert!(
            matches!(
                read_qasm2(
                    &format!("{HEADER} qreg q[1]; u1({expression}) q[0];"),
                    QasmLimits::default()
                ),
                Err(Error::QasmSyntax { .. })
            ),
            "accepted {expression}"
        );
    }
}

#[test]
fn each_parsed_gate_matches_its_defining_matrix_independently_of_the_writer() {
    let one = Cyclotomic8::ONE;
    let zero = Cyclotomic8::ZERO;
    let minus = Cyclotomic8::integer(-1);
    let i = Cyclotomic8::omega(2);
    let minus_i = Cyclotomic8::omega(6);
    let h = Cyclotomic8::inv_sqrt_two();
    for (text, expected) in [
        ("h", vec![h, h, h, h.checked_neg().unwrap()]),
        ("x", vec![zero, one, one, zero]),
        ("z", vec![one, zero, zero, minus]),
        ("s", vec![one, zero, zero, i]),
        ("sdg", vec![one, zero, zero, minus_i]),
        ("t", vec![one, zero, zero, Cyclotomic8::omega(1)]),
        ("tdg", vec![one, zero, zero, Cyclotomic8::omega(7)]),
        ("u1(-3*pi/4)", vec![one, zero, zero, Cyclotomic8::omega(5)]),
    ] {
        let p = read_qasm2(
            &format!("{HEADER} qreg q[1]; {text} q[0];"),
            QasmLimits::default(),
        )
        .unwrap();
        assert_eq!(
            evaluate(&p.to_graph().unwrap(), EvaluationLimits::default())
                .unwrap()
                .data(),
            expected,
            "gate {text}"
        );
    }
    for text in ["cx", "CX", "cz", "swap"] {
        let p = read_qasm2(
            &format!("{HEADER} qreg q[2]; {text} q[0],q[1];"),
            QasmLimits::default(),
        )
        .unwrap();
        let m = evaluate(&p.to_graph().unwrap(), EvaluationLimits::default()).unwrap();
        for col in 0..4 {
            let expected_row = match text {
                "cx" | "CX" if col & 2 != 0 => col ^ 1,
                "swap" => ((col & 1) << 1) | (col >> 1),
                _ => col,
            };
            for row in 0..4 {
                let expected = if row != expected_row {
                    zero
                } else if text == "cz" && col == 3 {
                    minus
                } else {
                    one
                };
                assert_eq!(
                    m.get(row, col),
                    Some(expected),
                    "gate {text} at {row},{col}"
                );
            }
        }
    }
}

#[test]
fn angle_token_grammar_accepts_separators_only_at_legal_boundaries() {
    for (expression, numerator, denominator) in [
        ("pi", 1, 1),
        ("2 * /*factor*/ pi", 2, 1),
        ("- 3 * pi / + 4", -3, 4),
        ("+pi / - 4", -1, 4),
        ("-0", 0, 1),
        ("0*pi/3", 0, 1),
        ("pi/2/3", 1, 6),
    ] {
        let program = read_qasm2(
            &format!("{HEADER} qreg q[1]; u1({expression}) q[0];"),
            QasmLimits::default(),
        )
        .unwrap();
        assert_eq!(
            program.gates(),
            &[Gate::ZPhase {
                qubit: 0,
                phase: RationalPhase::new(numerator, denominator).unwrap()
            }]
        );
    }
    for expression in [
        "",
        "-",
        "pi/",
        "pi/-",
        "2+pi",
        "2*p",
        "2*pi+1",
        "pi/x",
        "pi/2/",
        "999999999999999999999999999999999999999999*pi",
    ] {
        assert!(
            read_qasm2(
                &format!("{HEADER} qreg q[1]; u1({expression}) q[0];"),
                QasmLimits::default()
            )
            .is_err(),
            "{expression}"
        );
    }
}

#[test]
fn definitions_broadcasts_and_expressions_match_their_written_expansion() {
    let source = |body: &str| {
        let text = format!("{HEADER} qreg q[2]; qreg r[2]; {body}");
        read_qasm2(&text, QasmLimits::default()).unwrap()
    };
    for (short, long) in [
        ("h q;", "h q[0]; h q[1];"),
        ("cx q,r;", "cx q[0],r[0]; cx q[1],r[1];"),
        ("cx q[1],r;", "cx q[1],r[0]; cx q[1],r[1];"),
        ("h q[0]; barrier q,r[1]; h q[0];", "h q[0]; h q[0];"),
        ("u1(pi/4/2) q[0];", "u1(pi/8) q[0];"),
        ("u1(-(pi/2-pi/8)*2) q[0];", "u1(-3*pi/4) q[0];"),
        ("u1(0.25*pi+0) q[0];", "u1(pi/4) q[0];"),
        ("u1(pi/pi*pi/(1+3)) q[0];", "u1(pi/4) q[0];"),
        (
            "gate rot(a,b) x,y { barrier x,y; u1(a+b) x; cx y,x; u1(-b/2) y; }
             gate twice(a) x,y { rot(a,pi/2) y,x; rot(2*a,a) x,y; }
             gate nothing() x {} nothing() q; twice(pi/8) q,r;",
            "u1(5*pi/8) r[0]; cx q[0],r[0]; u1(-pi/4) q[0];
             u1(3*pi/8) q[0]; cx r[0],q[0]; u1(-pi/16) r[0];
             u1(5*pi/8) r[1]; cx q[1],r[1]; u1(-pi/4) q[1];
             u1(3*pi/8) q[1]; cx r[1],q[1]; u1(-pi/16) r[1];",
        ),
    ] {
        assert_eq!(source(short), source(long), "{short}");
    }
    // Without the include, a source may define its own h, but not both.
    let own = "OPENQASM 2.0; gate h a { U(pi/2,0,pi) a; } qreg q[1]; h q;";
    assert!(read_qasm2(own, QasmLimits::default()).is_ok());
    let both = own.replace("qreg", "include \"qelib1.inc\"; qreg");
    let result = read_qasm2(&both, QasmLimits::default());
    assert!(matches!(result, Err(Error::QasmSyntax { .. })));
}
#[test]
fn definition_expansion_is_bounded() {
    let read = |body: &str, limits| read_qasm2(&format!("{HEADER} {body}"), limits);
    // Sixty levels of doubling would need 2^60 calls without emitting one gate.
    let mut body = String::from("gate g0 a {} ");
    for k in 1..60 {
        body += &format!("gate g{k} a {{ g{0} a; g{0} a; }} ", k - 1);
    }
    let limits = QasmLimits::default();
    assert_eq!(
        read(&(body + "qreg q[1]; g59 q;"), limits),
        Err(Error::QasmLimit(Some("max_tokens")))
    );
    let mut body = String::from("gate g0 a {} ");
    for k in 1..300 {
        body += &format!("gate g{k} a {{ g{} a; }} ", k - 1);
    }
    let deep = body.clone() + "qreg q[1]; g299 q;";
    assert_eq!(read(&deep, limits), Err(Error::QasmLimit(None)));
    assert!(read(&(body + "qreg q[1]; g256 q;"), limits).is_ok());
    let nested = format!("qreg q[1]; u1({}pi{}) q;", "(".repeat(65), ")".repeat(65));
    assert_eq!(read(&nested, limits), Err(Error::QasmLimit(None)));
    let duplicate = "gate g a,b { cx a,b; } qreg q[2]; g q[0],q[0];";
    assert_eq!(read(duplicate, limits), Err(Error::InvalidQubit));
}
