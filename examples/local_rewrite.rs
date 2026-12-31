// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Fuse two spiders and remove the remaining identity with audited rewrites.
use geozx::rewrite::{RuleId, StopReason, Verification, simplify};
use geozx::{EdgeKind, Graph, NodeKind, RationalPhase, Result};

fn main() -> Result<()> {
    let mut graph = Graph::default();
    let site = graph.space().standard_site().expect("R^0 standard site");
    let input = graph.add_node(NodeKind::Boundary, site, None)?;
    let a = graph.add_node(NodeKind::ZSpider, site, Some(RationalPhase::new(1, 4)?))?;
    let b = graph.add_node(NodeKind::ZSpider, site, Some(RationalPhase::new(7, 4)?))?;
    let output = graph.add_node(NodeKind::Boundary, site, None)?;
    graph.add_edge(input, a, EdgeKind::Plain)?;
    graph.add_edge(a, b, EdgeKind::Plain)?;
    graph.add_edge(b, output, EdgeKind::Plain)?;
    graph.set_boundaries(vec![input], vec![output])?;
    let report = simplify(&mut graph, &RuleId::ALL, 16, Verification::default())?;
    for step in report.steps {
        println!(
            "{}: {:?}, scalar {:?} -> {:?}",
            step.rule.as_str(),
            step.semantics,
            step.scalar_before,
            step.scalar_after
        );
    }
    println!(
        "stop: {:?}; nodes: {}; edges: {}",
        report.stop,
        graph.nodes().count(),
        graph.edges().count()
    );
    // Phases 1/4 and 7/4 cancel, so that a wire remains.
    assert_eq!(report.stop, StopReason::NoMatch);
    assert_eq!((graph.node_count(), graph.edge_count()), (2, 1));
    Ok(())
}
