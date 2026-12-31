// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Fuse two phase gadgets with the same support in a diagram.
use geozx::{
    graph_gadget::{GraphGadgetOptions, fuse_phase_gadgets},
    graphlike::GraphLike,
    *,
};
fn spider(graph: &mut Graph, phase: RationalPhase) -> Result<NodeId> {
    graph.add_node(
        NodeKind::ZSpider,
        graph.space().standard_site().unwrap(),
        Some(phase),
    )
}
fn main() -> Result<()> {
    let mut graph = Graph::default();
    let mut support = vec![];
    let mut outputs = vec![];
    for _ in 0..2 {
        let v = spider(&mut graph, RationalPhase::ZERO)?;
        let b = graph.add_node(
            NodeKind::Boundary,
            graph.space().standard_site().unwrap(),
            None,
        )?;
        graph.add_edge(b, v, EdgeKind::Plain)?;
        support.push(v);
        outputs.push(b);
    }
    for _ in 0..2 {
        let axel = spider(&mut graph, RationalPhase::ZERO)?;
        let leaf = spider(&mut graph, RationalPhase::new(1, 4)?)?;
        graph.add_edge(axel, leaf, EdgeKind::Hadamard)?;
        for &v in &support {
            graph.add_edge(axel, v, EdgeKind::Hadamard)?;
        }
    }
    graph.set_boundaries(vec![], outputs)?;
    let source = GraphLike::new(graph)?;
    let report = fuse_phase_gadgets(&source, GraphGadgetOptions::default())?;
    assert_eq!(report.steps.len(), 1);
    assert_eq!(report.steps[0].phase_after, RationalPhase::new(1, 2)?);
    println!(
        "Vertices: {} -> {}; two quarter-pi gadgets fused into one half-pi gadget.",
        source.graph().node_count(),
        report.graph.graph().node_count()
    );
    println!(
        "Full tensor equality including normalized-H scalar: {:?}.",
        report.semantics
    );
    Ok(())
}
