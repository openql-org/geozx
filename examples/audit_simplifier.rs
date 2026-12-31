// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Read OpenQASM 2 files, reduce their phases, resynthesize them, and prove the
//! results equivalent. Each stage has its own work budget, and progress goes to stderr. The
//! exit code is nonzero if a file cannot be processed or a result differs from its source:
//! cargo run --release --example audit_simplifier -- [--max-work N] [--no-extract] FILE...
use geozx::{
    circuit::Gate,
    optimization::optimize_local,
    phase_teleportation::{TeleportationOptions, teleport_phases},
    program::{Program, ProgramLimits},
    qasm::{QasmLimits, read_qasm2},
    rewrite::Verification,
    simplify::{Equivalence, SimplifyOptions, check_equivalence, resynthesize},
    t_reduction::{TReductionOptions, reduce_t_count},
};
use std::{process::ExitCode, time::Instant};

fn t_count(program: &Program) -> usize {
    let odd = |gate: &&Gate| match gate {
        Gate::ZPhase { phase, .. } | Gate::XPhase { phase, .. } => phase.denominator() > 2,
        _ => false,
    };
    program.gates().iter().filter(odd).count()
}
fn audit(path: &str, max_work: usize, extract: bool) -> Result<String, Box<dyn std::error::Error>> {
    let program = ProgramLimits {
        max_qubits: 4096,
        max_gates: 20_000_000,
    };
    let limits = QasmLimits {
        max_bytes: 100_000_000,
        max_tokens: 20_000_000,
        program,
    };
    let verification = Verification::NotRequested;
    let source = read_qasm2(&std::fs::read_to_string(path)?, limits)?;
    let mut line = format!(
        "{},{},{},{}",
        source.qubits(),
        source.gates().len(),
        source.cnot_count(),
        t_count(&source)
    );
    let start = Instant::now();
    let teleported = teleport_phases(
        &source,
        TeleportationOptions {
            limits: program,
            max_work,
            verification,
        },
    )?;
    line += &format!(
        ",{},{:.2}",
        teleported.non_clifford_after,
        start.elapsed().as_secs_f64()
    );
    let start = Instant::now();
    let local = optimize_local(&teleported.program, program)?.program;
    line += &format!(
        ",{},{:.2}",
        local.cnot_count(),
        start.elapsed().as_secs_f64()
    );
    let start = Instant::now();
    let options = TReductionOptions {
        limits: program,
        max_work: max_work.min(5_000_000_000),
        verify: true,
    };
    let reduced = reduce_t_count(&local, options)?;
    let reduced = optimize_local(&reduced.program, program)?.program;
    line += &format!(
        ",{},{},{:.2}",
        t_count(&reduced),
        reduced.cnot_count(),
        start.elapsed().as_secs_f64()
    );
    eprintln!("{path}: phases reduced: {line}");
    let options = SimplifyOptions {
        max_work,
        verification,
        ..Default::default()
    };
    let start = Instant::now();
    let result = extract.then(|| resynthesize(&source, program, options));
    let extracted = match result {
        None => {
            line += ",-,-,-";
            None
        }
        Some(Ok(result)) => {
            line += &format!(
                ",{},{},{:.2}",
                result.gates().len(),
                result.cnot_count(),
                start.elapsed().as_secs_f64()
            );
            Some(result)
        }
        Some(Err(error)) => {
            line += &format!(",{},,", error.code());
            None
        }
    };
    eprintln!("{path}: extracted: {line}");
    // The third-order stage compares its blocks itself.
    for result in [Some(local), extracted] {
        let start = Instant::now();
        let verdict = match result.map(|r| check_equivalence(&source, &r, max_work)) {
            None => "-",
            Some(Ok(Equivalence::Equal)) => "equal",
            Some(Ok(Equivalence::Proportional(..) | Equivalence::Different)) => {
                return Err(format!("{line},DIFFERENT").into());
            }
            Some(Ok(Equivalence::Undecided)) => "undecided",
            Some(Err(error)) => error.code(),
        };
        line += &format!(",{verdict},{:.2}", start.elapsed().as_secs_f64());
        eprintln!("{path}: checked: {line}");
    }
    Ok(line)
}
fn main() -> ExitCode {
    println!(
        "file,qubits,gates,cnots,t,teleported_t,s,local_cnots,s,third_order_t,cnots,s,\
         extracted_gates,cnots,extract_s,\
         local_check,s,extracted_check,s"
    );
    let mut paths: Vec<_> = std::env::args().skip(1).collect();
    let mut max_work = 5_000_000_000;
    if paths.first().is_some_and(|arg| arg == "--max-work") {
        let value = paths.get(1).and_then(|value| value.parse().ok());
        max_work = value.expect("--max-work needs an integer");
        paths.drain(..2);
    }
    let extract = paths.first().is_none_or(|arg| arg != "--no-extract");
    if !extract {
        paths.remove(0);
    }
    let mut code = ExitCode::SUCCESS;
    for path in paths {
        match audit(&path, max_work, extract) {
            Ok(line) => println!("{path},{line}"),
            Err(error) => {
                println!("{path},{error}");
                code = ExitCode::FAILURE;
            }
        }
    }
    code
}
