// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Small diagrams for the tests of the axioms.
use geozx::{rewrite::axiom::Axiom, *};

pub type Phase = RationalPhase;
pub fn phase(n: i128, d: i128) -> Phase {
    Phase::new(n, d).unwrap()
}
pub fn limits() -> EvaluationLimits {
    EvaluationLimits::default()
}
pub fn sides(axiom: Axiom) -> [Graph; 2] {
    axiom.equation().unwrap()
}
pub type Generator = (NodeKind, Option<Phase>);
pub fn z(phase: Phase) -> Generator {
    (NodeKind::ZSpider, Some(phase))
}
pub fn x(phase: Phase) -> Generator {
    (NodeKind::XSpider, Some(phase))
}
pub fn network(nodes: &[Generator], edges: &[[usize; 2]], ends: [&[usize]; 2]) -> Graph {
    let mut graph = Graph::default();
    let site = graph.space().standard_site().unwrap();
    let mut add = |(kind, phase)| graph.add_node(kind, site, phase).unwrap();
    let ids: Vec<_> = nodes.iter().map(|&n| add(n)).collect();
    let ends = ends.map(|side| {
        let side = side
            .iter()
            .map(|&k| (add((NodeKind::Boundary, None)), ids[k]));
        side.collect::<Vec<_>>()
    });
    let inner = edges.iter().map(|&[a, b]| (ids[a], ids[b]));
    let inner: Vec<_> = inner.collect();
    for &(a, b) in inner.iter().chain(&ends[0]).chain(&ends[1]) {
        graph.add_edge(a, b, EdgeKind::Plain).unwrap();
    }
    let [inputs, outputs] = ends.map(|side| side.into_iter().map(|(id, _)| id).collect());
    graph.set_boundaries(inputs, outputs).unwrap();
    graph
}
