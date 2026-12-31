// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Read OpenQASM 2 with angles outside Clifford+T, and evaluate the diagram approximately.
use geozx::{diagram::DiagramLimits, qasm::*, *};
fn main() -> Result<()> {
    let source = "OPENQASM 2.0; include \"qelib1.inc\"; qreg q[2];
        rz(pi/3) q[0]; cu(pi/2,pi/3,-pi/5,pi/7) q[0],q[1];";
    let diagram = read_qasm2_diagram(source, QasmLimits::default(), DiagramLimits::default())?;
    diagram.unscaled_graph().validate()?;
    let matrix = diagram.evaluate_complex(EvaluationLimits::default())?;
    assert_eq!(matrix.inputs(), 2);
    assert_eq!(matrix.outputs(), 2);
    println!(
        "Imported {} vertices with stored multiplier {:?}.",
        diagram.unscaled_graph().node_count(),
        diagram.factor()
    );
    println!(
        "Approximate full matrix has {} entries; global phases are retained.",
        matrix.data().len()
    );
    Ok(())
}
