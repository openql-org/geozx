// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Cancel and merge neighboring gates, and write the result as OpenQASM 2.
use geozx::{
    Result,
    optimization::optimize_local,
    qasm::{QasmLimits, read_qasm2, write_qasm2},
    simplify::{Equivalence, check_equivalence},
};
fn main() -> Result<()> {
    let source = "OPENQASM 2.0; include \"qelib1.inc\"; qreg q[3];
        cx q[0],q[1]; h q[2]; h q[0]; rz(pi/3) q[0]; h q[0];
        rx(-pi/3) q[0]; cx q[0],q[1];";
    let input = read_qasm2(source, QasmLimits::default())?;
    let report = optimize_local(&input, Default::default())?;
    println!(
        "Gates: {} -> {}; depth: {} -> {}",
        report.before.gates, report.after.gates, report.before.depth, report.after.depth
    );
    assert!(report.after.gates < report.before.gates);
    let relation = check_equivalence(&input, &report.program, 1 << 20)?;
    assert_eq!(relation, Equivalence::Equal);
    println!("Global factor retained: {:?}", report.program.factor());
    println!("{}", write_qasm2(&report.program, QasmLimits::default())?);
    Ok(())
}
