// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Derive that two H cancel from the axioms of the Clifford+T fragment, then replay it.
use geozx::{
    EdgeKind, Graph, NodeKind, RationalPhase, Result,
    rewrite::{Verification, axiom::*},
};

fn wire_through(boxes: usize) -> Result<Graph> {
    let mut graph = Graph::default();
    let site = graph.space().standard_site().expect("R^0 standard site");
    let mut nodes = vec![graph.add_node(NodeKind::Boundary, site, None)?];
    for _ in 0..boxes {
        nodes.push(graph.add_node(NodeKind::Hadamard, site, None)?);
    }
    nodes.push(graph.add_node(NodeKind::Boundary, site, None)?);
    for pair in nodes.windows(2) {
        graph.add_edge(pair[0], pair[1], EdgeKind::Plain)?;
    }
    graph.set_boundaries(vec![nodes[0]], vec![nodes[boxes + 1]])?;
    Ok(graph)
}
fn main() -> Result<()> {
    let mut proof = Derivation::new(&wire_through(2)?)?;
    let color = Axiom::H {
        alpha: RationalPhase::ZERO,
        legs: 2,
    };
    // Put a red spider on the wire between the boxes, change its color, and remove it.
    let steps = [
        (AxiomStep::from(Axiom::S2).swap_colors().reversed(), 1),
        (color.into(), 0),
        (Axiom::S2.into(), 0),
    ];
    for (step, choice) in steps {
        let found = find_occurrences(proof.current(), step, choice + 1, 1000)?;
        let report = proof.step(step, &found[choice], Verification::default())?;
        println!(
            "{}: {} nodes, {:?}",
            step.axiom.name(),
            proof.current().node_count(),
            report.semantics
        );
    }
    let proved = proof.proves(&wire_through(0)?, Verification::NotRequested, 1000)?;
    println!("H H = wire: {proved}");
    assert!(proved);
    Ok(())
}
