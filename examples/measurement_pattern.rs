// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Extract a measurement pattern from a Pauli flow, and compare its corrected branches with the
//! source.
use geozx::{diagram::DiagramLimits, graphlike::GraphLike, measurement_pattern::*, *};
fn main() -> Result<()> {
    // An isolated Y-labelled spider has Pauli flow but no focused XY gflow.
    let mut graph = Graph::default();
    let site = graph.space().standard_site().unwrap();
    graph.add_node(NodeKind::ZSpider, site, Some(RationalPhase::new(1, 2)?))?;
    let graph = GraphLike::new(graph)?;
    let pattern = extract_measurement_pattern(&graph, PatternOptions::default())?;
    let expected = evaluate(graph.graph(), EvaluationLimits::default())?;
    for outcome in [false, true] {
        let diagram = pattern.corrected_branch(&[outcome], DiagramLimits::default())?;
        assert_eq!(diagram.evaluate(EvaluationLimits::default())?, expected);
    }
    println!("Both corrected branches equal 1+i exactly, including their global phases.");
    Ok(())
}
