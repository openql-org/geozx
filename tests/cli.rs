// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{
    cli::{CliError, run},
    qasm::{QasmLimits, read_qasm2},
    *,
};
use std::{
    io::{self, Read, Write},
    process::{Command, Stdio},
};
const INPUT: &str =
    "OPENQASM 2.0; include \"qelib1.inc\"; qreg q[3]; h q[0]; h q[0]; cx q[0],q[2]; cx q[0],q[2];";
fn call(args: &[&str], source: &str) -> (String, String, std::result::Result<(), CliError>) {
    let args: Vec<_> = args.iter().map(|s| s.to_string()).collect();
    let mut output = vec![];
    let mut report = vec![];
    let result = run(&args, &mut source.as_bytes(), &mut output, &mut report);
    (
        String::from_utf8(output).unwrap(),
        String::from_utf8(report).unwrap(),
        result,
    )
}
#[test]
fn help_version_inspection_optimization_extraction_and_matrices_are_usable() {
    for args in [vec![], vec!["--help"], vec!["--version"]] {
        let (out, _, r) = call(&args, "");
        r.unwrap();
        assert!(!out.is_empty());
    }
    let (out, _, r) = call(&["inspect", "-"], INPUT);
    r.unwrap();
    assert!(out.contains("\"gates\":4"));
    assert!(out.contains("\"depth\":4"));
    for args in [
        vec!["optimize"],
        vec!["optimize", "--no-verify"],
        vec!["extract"],
        vec!["extract", "--no-verify"],
    ] {
        let (out, report, r) = call(&args, INPUT);
        r.unwrap();
        let parsed = read_qasm2(&out, Default::default()).unwrap();
        let matrix = evaluate(
            &parsed.to_graph().unwrap(),
            EvaluationLimits {
                max_edges: 2048,
                ..Default::default()
            },
        )
        .unwrap();
        for row in 0..8 {
            for col in 0..8 {
                assert_eq!(
                    matrix.get(row, col),
                    Some(Cyclotomic8::integer(i128::from(row == col)))
                );
            }
        }
        assert!(report.contains("\"command\""));
    }
    let source = "OPENQASM 2.0; include \"qelib1.inc\"; qreg q[1]; h q[0];";
    let (out, _, r) = call(&["matrix"], source);
    r.unwrap();
    assert!(out.contains("\"approximate\":false"));
    assert!(out.contains("\"coefficients\":[\"0\",\"1\",\"0\",\"-1\"]"));
    let (out, _, r) = call(&["matrix", "--approximate"], source);
    r.unwrap();
    assert!(out.contains("\"approximate\":true"));
    assert!(out.contains("0.707106"));
    let source = "OPENQASM 2.0; include \"qelib1.inc\"; qreg q[1]; rz(pi/3) q[0];";
    let (out, _, r) = call(&["optimize"], source);
    r.unwrap();
    assert!(read_qasm2(&out, Default::default()).is_ok());
    let (out, _, r) = call(&["matrix"], source);
    assert!(matches!(r, Err(CliError::Core(Error::UnsupportedPhase))));
    assert!(out.is_empty());
    assert!(call(&["matrix", "--approximate"], source).2.is_ok());
}
#[test]
fn routing_options_and_budgets_reach_their_core_implementations() {
    let source =
        "OPENQASM 2.0; include \"qelib1.inc\"; qreg q[3]; cx q[0],q[2]; h q[0]; cx q[1],q[2];";
    for flags in [
        vec!["route", "--coupling", "0:1:1,1:2:2"],
        vec!["route", "--coupling", "0:1:1,1:2:2", "--blocks"],
        vec![
            "route",
            "--coupling",
            "1:0:1,1:2:2",
            "--directed",
            "--hadamard-cost",
            "3",
            "--restore-each",
            "--no-verify",
        ],
    ] {
        let (out, report, r) = call(&flags, source);
        r.unwrap();
        assert!(report.contains("\"native_cost\""));
        let result = read_qasm2(&out, Default::default()).unwrap();
        let expected = read_qasm2(source, Default::default()).unwrap();
        let limits = EvaluationLimits {
            max_edges: 2048,
            ..Default::default()
        };
        assert_eq!(
            evaluate(&result.to_graph().unwrap(), limits).unwrap(),
            evaluate(&expected.to_graph().unwrap(), limits).unwrap()
        );
    }
    assert!(
        call(&["route", "--coupling", ""], "OPENQASM 2.0; qreg q[1];")
            .2
            .is_ok()
    );
    for (flag, value) in [
        ("--max-gates", "0"),
        ("--max-work", "0"),
        ("--max-vertices", "0"),
        ("--max-tokens", "0"),
    ] {
        let error = call(&["extract", flag, value], INPUT).2.unwrap_err();
        assert!(
            matches!(&error, CliError::Core(e) if e.code().ends_with("Limit")),
            "{error}"
        );
    }
    assert!(
        call(
            &[
                "inspect",
                "--max-gates",
                "4",
                "--max-work",
                "10000",
                "--max-vertices",
                "256",
                "--max-tokens",
                "1000",
                "--max-bytes",
                "1000"
            ],
            INPUT
        )
        .2
        .is_ok()
    );
}
#[test]
fn malformed_arguments_limits_and_input_never_produce_partial_circuits() {
    let (out, _, result) = call(&["route", "--coupling", ""], INPUT);
    let error = result.unwrap_err();
    assert!(error.to_string().starts_with("NoRoute:"));
    assert!(out.is_empty());
    let cases = [
        vec!["unknown"],
        vec!["inspect", "--unknown"],
        vec!["inspect", "--max-gates"],
        vec!["inspect", "--max-gates", "-1"],
        vec!["inspect", "--hadamard-cost", "NaN"],
        vec!["inspect", "a", "b"],
        vec!["inspect", "-", "-"],
        vec!["inspect", "-", "a"],
        vec!["inspect", "--approximate"],
        vec!["inspect", "--directed"],
        vec!["inspect", "--coupling", ""],
        vec!["inspect", "--restore-each"],
        vec!["inspect", "--blocks"],
        vec!["route", "--coupling", "0:1:1", "--blocks", "--restore-each"],
        vec!["inspect", "--hadamard-cost", "2"],
        vec!["route"],
        vec!["route", "--coupling", "a"],
        vec!["route", "--coupling", "a:1:1"],
        vec!["route", "--coupling", "0:a:1"],
        vec!["route", "--coupling", "0:1:-1"],
    ];
    for args in cases {
        let (out, _, r) = call(&args, INPUT);
        let error = r.unwrap_err();
        assert!(!error.to_string().is_empty());
        assert!(out.is_empty());
    }
    for args in [
        vec!["inspect", "--max-bytes", "5"],
        vec!["route", "--coupling", "0:1:12345", "--max-bytes", "1"],
    ] {
        let (out, _, r) = call(&args, INPUT);
        assert!(matches!(
            r,
            Err(CliError::Core(Error::QasmLimit(Some("max_bytes"))))
        ));
        assert!(out.is_empty());
    }
    let (out, _, r) = call(&["inspect", "--max-bytes", &usize::MAX.to_string()], INPUT);
    assert!(matches!(r, Err(CliError::Core(Error::QasmLimit(None)))));
    assert!(out.is_empty());
    let (out, _, r) = call(&["inspect"], "not qasm");
    let position = |e: &CliError| match e {
        CliError::Syntax { line, column, .. } => Some((*line, *column)),
        _ => None,
    };
    assert_eq!(position(&r.unwrap_err()), Some((1, 1)));
    assert!(out.is_empty());
    let (out, _, r) = call(
        &["matrix", "--approximate", "--max-bytes", "100"],
        "OPENQASM 2.0; qreg q[2];",
    );
    assert!(matches!(
        r,
        Err(CliError::Core(Error::QasmLimit(Some("max_bytes"))))
    ));
    assert!(out.is_empty());
    let coupling = vec!["0:1:1"; 16385].join(",");
    assert!(matches!(
        call(&["route", "--coupling", &coupling], INPUT).2,
        Err(CliError::Core(Error::RoutingLimit(Some("max_edges"))))
    ));
}
struct Fails;
impl Read for Fails {
    fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
        Err(io::Error::other("read fixture"))
    }
}
impl Write for Fails {
    fn write(&mut self, _: &[u8]) -> io::Result<usize> {
        Err(io::Error::other("write fixture"))
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
#[test]
fn stream_errors_and_missing_files_are_returned() {
    let args = vec!["inspect".into()];
    let mut out = vec![];
    let err = run(&args, &mut Fails, &mut out, &mut vec![]).unwrap_err();
    assert!(err.to_string().starts_with("Io:"));
    let unwritten = run(&args, &mut INPUT.as_bytes(), &mut Fails, &mut vec![]);
    assert!(matches!(unwritten, Err(CliError::Io(_))));
    let optimize = ["optimize".into()];
    let unreported = run(&optimize, &mut INPUT.as_bytes(), &mut out, &mut Fails);
    assert!(matches!(unreported, Err(CliError::Io(_))));
    let missing = "/geozx-missing-file-fixture";
    for args in [vec!["inspect", missing], vec!["compare", "--with", missing]] {
        let error = call(&args, INPUT).2.unwrap_err().to_string();
        assert!(error.starts_with(&format!("Io: {missing}: ")), "{error}");
    }
}
#[test]
fn real_binary_reads_stdin_files_and_returns_failure_status() {
    let binary = env!("CARGO_BIN_EXE_geozx");
    let mut child = Command::new(binary)
        .arg("optimize")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(INPUT.as_bytes())
        .unwrap();
    let result = child.wait_with_output().unwrap();
    assert!(result.status.success());
    assert!(
        read_qasm2(
            std::str::from_utf8(&result.stdout).unwrap(),
            QasmLimits::default()
        )
        .unwrap()
        .gates()
        .is_empty()
    );
    let result = Command::new(binary).arg("wrong-command").output().unwrap();
    assert!(!result.status.success());
    assert!(result.stdout.is_empty());
    assert!(String::from_utf8(result.stderr).unwrap().contains("Usage:"));
    let path = std::env::temp_dir().join(format!("geozx-cli-input-{}.qasm", std::process::id()));
    std::fs::write(&path, INPUT).unwrap();
    let result = Command::new(binary)
        .arg("inspect")
        .arg(&path)
        .output()
        .unwrap();
    std::fs::remove_file(path).unwrap();
    assert!(result.status.success());
    assert!(
        String::from_utf8(result.stdout)
            .unwrap()
            .contains("\"qubits\":3")
    );
}

#[cfg(unix)]
#[test]
fn arguments_that_are_not_utf8_are_a_usage_error() {
    use std::os::unix::ffi::OsStrExt;
    let name = std::ffi::OsStr::from_bytes(b"\xff.qasm");
    let mut command = Command::new(env!("CARGO_BIN_EXE_geozx"));
    let result = command.arg("inspect").arg(name).output().unwrap();
    assert_eq!(result.status.code(), Some(1));
    assert!(result.stdout.is_empty());
    let report = String::from_utf8(result.stderr).unwrap();
    assert!(report.starts_with("Usage: "), "{report}");
}

const HEAD: &str = "OPENQASM 2.0; include \"qelib1.inc\";";
#[test]
fn compare_amplitude_random_and_link_report_exact_results() {
    let ok = |args: &[&str], source: &str| {
        let (out, report, result) = call(args, source);
        result.unwrap();
        assert!(report.is_empty());
        out
    };
    let path = std::env::temp_dir().join(format!("geozx-cli-{}.qasm", std::process::id()));
    std::fs::write(&path, format!("{HEAD} qreg q[1]; z q;")).unwrap();
    let with = ["compare", "--with", path.to_str().unwrap()];
    for (gates, relation) in [
        ("s q; s q;", "\"equal\""),
        ("x q;", "\"different\""),
        ("t q;", "\"undecided\""),
        ("rz(pi) q;", "\"proportional\""),
    ] {
        let out = ok(&with, &format!("{HEAD} qreg q[1]; {gates}"));
        assert!(out.contains(relation), "{out}");
        // rz(pi) = exp(-i pi/2) Z.
        assert_eq!(out.contains("\"phase\":\"3/2\""), gates.starts_with("rz"));
    }
    std::fs::remove_file(&path).unwrap();
    // <11| CX (H x I) |00> = 1/sqrt(2) = (w - w^3)/2.
    let bell = format!("{HEAD} qreg q[2]; h q[0]; cx q[0],q[1];");
    let out = ok(&["amplitude", "--in", "00", "--out", "11"], &bell);
    assert!(
        out.contains("[\"0\",\"1\",\"0\",\"-1\"],\"exponent\":1"),
        "{out}"
    );
    let args = "random --qubits 3 --gates 40 --hadamard 0.3 --t 0.1 --seed 5";
    let args: Vec<_> = args.split(' ').collect();
    let random = ok(&args, "");
    let narrow = [&args[..], &["--max-qubits", "2"]].concat();
    let (_, _, result) = call(&narrow, "");
    assert!(matches!(
        result,
        Err(CliError::Core(Error::ProgramLimit(Some("max_qubits"))))
    ));
    assert_eq!(random, ok(&args, ""));
    assert_eq!(
        read_qasm2(&random, Default::default())
            .unwrap()
            .gates()
            .len(),
        40
    );
    let out = ok(
        &["link", "--braid", "1,1,1", "--strands", "2", "--prime", "3"],
        "",
    );
    assert_eq!(
        out,
        "{\"components\":1,\"writhe\":3,\"jones_sqrt_t\":[[2,\"1\"],[6,\"1\"],[8,\"-1\"]],\
         \"prime\":3,\"khovanov\":[[0,1,1],[0,3,1],[2,5,1],[3,9,1]]}\n"
    );
    let out = ok(&["link", "--braid", "", "--strands", "2"], "");
    assert!(out.contains("\"components\":2"));
}
#[test]
fn graph_and_rank_width_accept_circuits_and_their_own_json() {
    let source = format!("{HEAD} qreg q[2]; h q; t q[0]; cx q[0],q[1]; tdg q[0];");
    let (json, _, result) = call(&["graph"], &source);
    result.unwrap();
    let graph = interchange::read_graph(&json, Default::default()).unwrap();
    for level in ["interior", "clifford", "full"] {
        let (out, report, result) = call(&["graph", "--level", level], &json);
        result.unwrap();
        assert!(report.contains("\"non_clifford\":[2,0]"), "{report}");
        let simplified = interchange::read_graph(&out, Default::default()).unwrap();
        let limits = EvaluationLimits::default();
        assert_eq!(evaluate(&simplified, limits), evaluate(&graph, limits));
    }
    for (format, start) in [("dot", "graph geozx"), ("svg", "<svg "), ("json", "{")] {
        let args = ["graph", "--format", format, "--level", "none"];
        let (out, _, result) = call(&args, &json);
        result.unwrap();
        assert!(out.starts_with(start));
    }
    let args = ["rank-width", "--iterations", "50", "--seed", "3"];
    let (out, _, result) = call(&args, &json);
    result.unwrap();
    assert!(out.contains(&format!("\"nodes\":{}", graph.node_count())));
    assert!(out.contains("\"tree\":["));
}
#[test]
fn wide_circuits_are_verified_without_a_matrix() {
    // Forty qubits exceed every matrix budget.
    let mut body = String::from("qreg q[40]; h q; ");
    for k in 0..39 {
        body += &format!("t q[{k}]; cx q[{k}],q[{0}]; tdg q[{k}]; s q[{0}]; ", k + 1);
    }
    let source = format!("{HEAD} {body}");
    for args in [
        vec!["optimize"],
        vec!["extract"],
        vec!["extract", "--level", "none"],
    ] {
        let (out, report, result) = call(&args, &source);
        result.unwrap();
        assert!(
            report.contains("\"proof\":\"DiagramReduction\""),
            "{report}"
        );
        assert!(read_qasm2(&out, Default::default()).is_ok());
    }
}
#[test]
fn new_options_are_checked_against_their_commands() {
    for args in [
        "compare",
        "amplitude --in 0",
        "random",
        "random --qubits 2 file",
        "random --qubits two",
        "random --qubits 1 --gates",
        "link --braid 1",
        "link --strands 2 --braid 1,x",
        "graph --format png",
        "graph --level all",
        "inspect --seed 1",
        "matrix --level full",
        "amplitude --in 2 --out 0",
        "optimize --with a",
    ] {
        let args: Vec<_> = args.split(' ').collect();
        let (out, _, result) = call(&args, INPUT);
        assert!(matches!(result, Err(CliError::Usage(_))), "{args:?}");
        assert!(out.is_empty());
    }
    let (_, _, result) = call(&["link", "--braid", "2", "--strands", "2"], "");
    assert!(matches!(result, Err(CliError::Core(Error::InvalidBraid))));
}
#[test]
fn ancillas_and_third_order_reduction_are_available() {
    let ok = |args: &[&str], source: &str| {
        let (output, _, result) = call(args, source);
        result.unwrap();
        output
    };
    let header = "OPENQASM 2.0; include \"qelib1.inc\";";
    let source = format!("{header} qreg q[4]; mcx q[0],q[1],q[2],q[3];");
    let (_, _, result) = call(
        &["inspect", "--ancillas", "1", "--max-qubits", "4"],
        &source,
    );
    assert!(matches!(
        result,
        Err(CliError::Core(Error::ProgramLimit(Some("max_qubits"))))
    ));
    let plain = ok(&["inspect"], &source);
    let wide = ok(&["inspect", "--ancillas", "1"], &source);
    assert!(plain.contains("\"qubits\":4") && wide.contains("\"qubits\":5"));
    // T on all fifteen parities of four qubits is the identity.
    let mut source = format!("{header} qreg q[4];");
    for mask in 1..16usize {
        let wires: Vec<_> = (0..4).filter(|q| mask >> q & 1 == 1).collect();
        let (target, rest) = wires.split_last().unwrap();
        let cnots: String = rest
            .iter()
            .map(|q| format!("cx q[{q}],q[{target}];"))
            .collect();
        source += &format!("{cnots} t q[{target}]; {cnots}");
    }
    let output = ok(&["optimize", "--reduce-t"], &source);
    let gates = read_qasm2(&output, QasmLimits::default()).unwrap();
    assert!(gates.gates().is_empty());
    // Many Clifford gates between few T gates are rewritten as Pauli rotations.
    let near = geozx::generate::RandomProgram {
        qubits: 6,
        gates: 400,
        hadamard: 0.4,
        t: 0.02,
        seed: 1,
    };
    let near = near.generate(Default::default()).unwrap();
    let local = geozx::optimization::optimize_local(&near, Default::default()).unwrap();
    let text = geozx::qasm::write_qasm2(&near, QasmLimits::default()).unwrap();
    let near = read_qasm2(&ok(&["optimize"], &text), QasmLimits::default()).unwrap();
    assert!(2 * near.cnot_count() < local.after.cnots);
    let level = ["graph", "--level", "third-order"];
    assert!(!ok(&level, &source).contains("1/4"));
    for args in [
        &["extract", "--reduce-t"][..],
        &["compare", "--ancillas", "1"],
    ] {
        assert!(matches!(call(args, &source).2, Err(CliError::Usage(_))));
    }
}
#[test]
fn a_global_phase_is_reported_and_written_only_on_request() {
    // (S H)^3 = exp(i pi/4) I.
    let source = format!("{HEAD} qreg q[1]; {}", "h q; s q; ".repeat(3));
    let expected = read_qasm2(&source, Default::default()).unwrap();
    let matrix = |p: &program::Program| evaluate(&p.to_graph().unwrap(), Default::default());
    let coupling = ["route", "--coupling", ""];
    for args in [&["optimize"][..], &["extract"], &coupling] {
        let (out, report, result) = call(&[args, &["--keep-global-phase"]].concat(), &source);
        result.unwrap();
        let output = read_qasm2(&out, Default::default()).unwrap();
        assert_eq!(matrix(&output), matrix(&expected));
        assert!(report.contains("\"global_phase\":\"encoded\""), "{report}");
        // Every circuit in the report has a count, and all are zero.
        let counts = report.matches("\"non_clifford\":").count();
        assert_eq!(counts, report.matches("\"non_clifford\":0,").count());
        assert_eq!(counts, if args == ["extract"] { 2 } else { 3 });
        assert!(!report.contains("non_clifford_phases"));
        let (out, report, result) = call(args, &source);
        result.unwrap();
        assert!(report.contains("\"global_phase\":\"omitted\""), "{report}");
        let output = read_qasm2(&out, Default::default()).unwrap();
        assert!(output.gates().len() <= 6);
        if args != coupling {
            assert!(output.gates().is_empty());
            // The report keeps the phase that the output lacks.
            let root = report.contains("[\"0\",\"1\",\"0\",\"0\"]");
            let phase = "\"phase_numerator\":\"1\",\"phase_denominator\":\"4\"";
            assert!(root || report.contains(phase), "{report}");
        }
    }
    let (out, _, result) = call(&["inspect"], &format!("{HEAD} qreg q[1]; t q; s q;"));
    result.unwrap();
    assert!(out.contains("\"non_clifford\":1,"), "{out}");
    let (_, _, result) = call(&["inspect", "--keep-global-phase"], INPUT);
    assert!(matches!(result, Err(CliError::Usage(_))));
}
#[test]
fn every_command_has_help_and_syntax_errors_have_lines() {
    let (all, _, result) = call(&["--help"], "");
    result.unwrap();
    for command in ["optimize", "link", "route"] {
        let (out, _, result) = call(&[command, "--help"], "");
        result.unwrap();
        assert_eq!(out, all);
    }
    let bad = "OPENQASM 2.0;\ninclude \"qelib1.inc\";\nqreg q[1];\n  h r[0];\n";
    let path = std::env::temp_dir().join(format!("geozx-line-{}.qasm", std::process::id()));
    std::fs::write(&path, bad).unwrap();
    let name = path.to_str().unwrap();
    let place = format!("QasmSyntax: {name}:4:");
    for args in [vec!["inspect", name], vec!["compare", "--with", name]] {
        let error = call(&args, INPUT).2.unwrap_err();
        assert!(error.to_string().starts_with(&place), "{error}");
        assert!(matches!(error, CliError::Syntax { line: 4, .. }));
    }
    std::fs::remove_file(&path).unwrap();
    let error = call(&["graph"], "{\n\"format\": ?}").2.unwrap_err();
    assert_eq!(error.to_string(), "InterchangeSyntax: stdin:2:11");
    // Columns count characters, and an offset after the end is the end.
    let at = |offset| Error::QasmSyntax { offset }.position("a\n\u{e9}b");
    let places = [at(0), at(1), at(2), at(4), at(9)];
    assert_eq!(places, [(1, 1), (1, 2), (2, 1), (2, 2), (2, 3)].map(Some));
    assert_eq!(Error::NoRoute.position("a"), None);
}
#[test]
fn circuits_with_measurement_are_inspected_compared_and_drawn() {
    // Teleportation of q[0] to q[2], and the same map by a swap and two random bits.
    let teleport = format!(
        "{HEAD} qreg q[3]; creg a[1]; creg b[1]; reset q[1]; reset q[2]; h q[1]; \
         cx q[1],q[2]; cx q[0],q[1]; h q[0]; measure q[0] -> a[0]; measure q[1] -> b[0]; \
         if(b==1) x q[2]; if(a==1) z q[2];"
    );
    let direct = format!(
        "{HEAD} qreg q[3]; creg a[1]; creg b[1]; reset q[1]; reset q[2]; swap q[0],q[2]; \
         h q[0]; h q[1]; measure q[0] -> a[0]; measure q[1] -> b[0];"
    );
    let (out, _, result) = call(&["inspect"], &teleport);
    result.unwrap();
    assert_eq!(
        out,
        "{\"qubits\":3,\"classical_registers\":[1, 1],\"gates\":6,\"measurements\":2,\
         \"resets\":2,\"conditional\":2}\n"
    );
    let path = std::env::temp_dir().join(format!("geozx-dynamic-{}.qasm", std::process::id()));
    std::fs::write(&path, direct).unwrap();
    let with = ["compare", "--with", path.to_str().unwrap()];
    let uncorrected = teleport.replace("if(b==1) x q[2];", "");
    for (source, relation) in [(&teleport, "equal"), (&uncorrected, "different")] {
        let (out, _, result) = call(&with, source);
        result.unwrap();
        let expected = format!("{{\"relation\":\"{relation}\",\"outcomes\":4}}\n");
        assert_eq!(out, expected);
    }
    // A unitary circuit has no outcomes, so it is no candidate for equality.
    let result = call(&with, INPUT).2;
    let mismatch = Err(Error::BoundaryTypeMismatch);
    assert!(matches!(result, Err(CliError::Core(e)) if Err::<(), _>(e.clone()) == mismatch));
    std::fs::remove_file(&path).unwrap();
    // Four outcomes come before the three qubits among the inputs of the drawn map.
    let (json, _, result) = call(&["graph"], &teleport);
    result.unwrap();
    let graph = interchange::read_graph(&json, Default::default()).unwrap();
    assert_eq!((graph.inputs().len(), graph.outputs().len()), (7, 3));
    let small = ["graph", "--max-vertices", "20"];
    let result = call(&small, &teleport).2;
    assert!(matches!(
        result,
        Err(CliError::Core(Error::ConstructionLimit(Some(
            "max_vertices"
        ))))
    ));
    for args in [vec!["optimize"], vec!["inspect", "--ancillas", "1"]] {
        let error = call(&args, &teleport).2.unwrap_err();
        assert!(error.to_string().contains("measurement"), "{error}");
    }
}
