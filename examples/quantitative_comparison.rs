// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Shorten a transport, and compare the directed distance in both directions.
use geozx::quantitative::{
    DirectedDistance, NumericalPolicy, SemanticRelation, compare, simplify_nonincreasing,
};
use geozx::rewrite::RuleId;
use geozx::{EdgeKind, EuclideanSpace, EvaluationLimits, Graph, NodeKind, Point, Result};

fn main() -> Result<()> {
    let mut space = EuclideanSpace::new(1);
    let p = space.add_site(Point::new(vec![0.])?)?;
    let q = space.add_site(Point::new(vec![3.])?)?;
    let r = space.add_site(Point::new(vec![2.])?)?;
    let mut graph = Graph::new(space);
    let input = graph.add_node(NodeKind::Boundary, p, None)?;
    let via = graph.add_node(NodeKind::Identity, q, None)?;
    let output = graph.add_node(NodeKind::Boundary, r, None)?;
    graph.add_edge(input, via, EdgeKind::Transport)?;
    graph.add_edge(via, output, EdgeKind::Transport)?;
    graph.set_boundaries(vec![input], vec![output])?;
    let before = graph.clone();
    let limits = EvaluationLimits::default();
    let policy = NumericalPolicy::default();
    let trace = simplify_nonincreasing(&mut graph, &RuleId::ALL, 8, limits, policy)?;
    for step in trace.steps {
        println!(
            "{}: {:?}; delta estimate {}",
            step.rewrite.rule.as_str(),
            step.certificate,
            step.costs.delta
        );
    }
    let forward = compare(&before, &graph, limits, policy)?;
    let reverse = compare(&graph, &before, limits, policy)?;
    println!("Semantics: {:?}", forward.semantics);
    println!(
        "Forward distance: {:?}; reverse: {:?}",
        forward.distance, reverse.distance
    );
    // The cost falls from 3 + 1 to 2.
    assert_eq!(forward.semantics, SemanticRelation::Equal);
    assert_eq!(forward.distance, DirectedDistance::FiniteEstimate(0.));
    assert_eq!(reverse.distance, DirectedDistance::FiniteEstimate(2.));
    Ok(())
}
