// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Teleportation with classically controlled corrections, for all outcomes at once.
use geozx::{Result, qasm::read_qasm2_dynamic, rewrite::Verification, simplify::SimplifyOptions};

const TELEPORT: &str = include_str!("data/teleport.qasm");

fn main() -> Result<()> {
    let read = |source: &str| read_qasm2_dynamic(source, Default::default())?.to_diagram(1 << 10);
    let teleport = read(TELEPORT)?;
    // The same map without entanglement: move the state, then prepare the random outcomes.
    let direct = r#"
        OPENQASM 2.0; include "qelib1.inc"; qreg q[3]; creg a[1]; creg b[1];
        reset q[1]; reset q[2]; swap q[0],q[2]; h q[0]; h q[1];
        measure q[0] -> a[0]; measure q[1] -> b[0];"#;
    let direct = read(direct)?;
    let equal = teleport.equals(&direct, Default::default())?;
    println!("equal for all outcomes: {equal}");
    let uncorrected = read(&TELEPORT.replace("if(b==1) x q[2];", ""))?;
    let unchanged = uncorrected.equals(&direct, Default::default())?;
    println!("without one correction: {unchanged}");
    assert!(equal && !unchanged);

    let options = SimplifyOptions {
        verification: Verification::NotRequested,
        ..Default::default()
    };
    let simple = teleport.simplify(1 << 10, options)?;
    let count = |d: &geozx::boolean_diagram::BooleanDiagram| d.graph().node_count();
    println!(
        "nodes: {} before, {} after",
        count(&teleport),
        count(&simple)
    );
    for (node, phase) in simple.phases() {
        println!(
            "node {}: phase {:?}",
            node.index(),
            phase.terms().collect::<Vec<_>>()
        );
    }
    Ok(())
}
