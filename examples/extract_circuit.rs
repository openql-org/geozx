// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Normalize a circuit as a graph-like diagram, remove Clifford spiders, extract a circuit, and
//! compare the complete matrices.
use geozx::{
    circuit::{Circuit, Gate},
    extraction::{ExtractionOptions, extract},
    graphlike::{GraphLikeLimits, normalize},
    rewrite::Verification,
    *,
};
fn main() -> Result<()> {
    let space = Graph::default().space().clone();
    let site = space.standard_site().unwrap();
    let mut circuit = Circuit::new(space, vec![site; 2])?;
    for gate in [
        Gate::H(0),
        Gate::ZPhase {
            qubit: 0,
            phase: RationalPhase::new(1, 2)?,
        },
        Gate::H(0),
        Gate::Cnot {
            control: 0,
            target: 1,
        },
        Gate::ZPhase {
            qubit: 1,
            phase: RationalPhase::new(1, 4)?,
        },
        Gate::Cnot {
            control: 0,
            target: 1,
        },
    ] {
        circuit.append(gate)?;
    }
    let limits = EvaluationLimits::default();
    let verification = Verification::Exact(limits);
    let mut graph = normalize(circuit.graph(), GraphLikeLimits::default(), verification)?;
    let before = graph.graph().nodes().count();
    let reductions = graph.reduce(1024, verification)?;
    let result = extract(
        &graph,
        ExtractionOptions {
            verification,
            ..ExtractionOptions::default()
        },
    )?;
    assert_eq!(
        evaluate(circuit.graph(), limits)?,
        evaluate(&result.to_graph()?, limits)?
    );
    println!(
        "Graph-like vertices: {} -> {}",
        before,
        graph.graph().nodes().count()
    );
    println!("Clifford eliminations: {}", reductions.steps.len());
    println!("Reduction stop: {:?}", reductions.stop);
    println!("Extracted gates: {}", result.gates().len());
    println!("Explicit scalar: {:?}", result.scalar());
    println!("Exact matrix equality verified, including scalar and boundary order.");
    Ok(())
}
