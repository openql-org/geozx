// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Find a Pauli flow and check its certificate independently.
use geozx::{graphlike::GraphLike, pauli_flow::*, *};
fn main() -> Result<()> {
    // A prepared, isolated Y measurement has Pauli flow: X anticommutes with Y.
    let mut graph = Graph::default();
    let site = graph.space().standard_site().unwrap();
    let measured = graph.add_node(NodeKind::ZSpider, site, Some(RationalPhase::new(1, 2)?))?;
    let graph = GraphLike::new(graph)?;
    let limits = PauliFlowLimits::default();
    let labels = xy_measurements(&graph, limits)?;
    let PauliFlowSearch::Found(certificate) = find_pauli_flow(&graph, &labels, limits)? else {
        return Err(Error::InvalidPauliFlow);
    };
    validate_pauli_flow(&graph, &labels, &certificate, limits)?;
    assert_eq!(
        certificate.corrections[&measured],
        [measured].into_iter().collect()
    );
    println!(
        "Checked Pauli flow: {} layers, self-correction by X.",
        certificate.layers.len()
    );
    Ok(())
}
