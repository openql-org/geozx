// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Extract a circuit with a checked gflow, merge equal parity phases, and read the written
//! OpenQASM 2 back.
use geozx::{
    extraction::{ExtractionOptions, extract_certified},
    gflow::GFlowLimits,
    graphlike::{GraphLikeLimits, normalize},
    phase_gadget::{PhaseOptimizationOptions, optimize_phase_blocks},
    qasm::{QasmLimits, read_qasm2, write_qasm2},
    rewrite::Verification,
    *,
};
fn main() -> Result<()> {
    let source = "OPENQASM 2.0; include \"qelib1.inc\"; qreg q[2];
        cx q[0],q[1]; t q[1]; t q[1]; cx q[0],q[1];";
    let program = read_qasm2(source, QasmLimits::default())?;
    let graph = program.to_graph()?;
    let graphlike = normalize(&graph, GraphLikeLimits::default(), Verification::default())?;
    let extracted = extract_certified(
        &graphlike,
        ExtractionOptions::default(),
        GFlowLimits::default(),
    )?;
    let limits = EvaluationLimits::default();
    assert_eq!(
        evaluate(&graph, limits)?,
        evaluate(&extracted.circuit.to_graph()?, limits)?
    );
    let report = optimize_phase_blocks(&program, PhaseOptimizationOptions::default())?;
    let qasm = write_qasm2(&report.program, QasmLimits::default())?;
    let reloaded = read_qasm2(&qasm, QasmLimits::default())?;
    assert_eq!(
        evaluate(&graph, limits)?,
        evaluate(&reloaded.to_graph()?, limits)?
    );
    println!("Validated gflow layers: {}", extracted.flow.layers.len());
    println!(
        "T count: {:?} -> {:?}",
        report.t_count_before, report.t_count_after
    );
    println!(
        "CNOT count: {} -> {} (candidate {:?}, {:?})",
        report.cnot_count_before,
        report.cnot_count_after,
        report.candidate_cnot_count,
        report.decision
    );
    println!("Exact scalar-preserving equality verified after extraction and QASM round trip.");
    println!("{qasm}");
    Ok(())
}
