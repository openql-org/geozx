// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Replace two transports through an intermediate site by a direct one.
use geozx::rewrite::{RuleId, Verification, simplify};
use geozx::{EdgeKind, EuclideanSpace, Graph, NodeKind, Point, Result, wire_cost};

fn main() -> Result<()> {
    let mut space = EuclideanSpace::new(2);
    let p = space.add_site(Point::new(vec![0., 0.])?)?;
    let q = space.add_site(Point::new(vec![1., 1.])?)?;
    let r = space.add_site(Point::new(vec![2., 0.])?)?;
    let mut graph = Graph::new(space);
    let input = graph.add_node(NodeKind::Boundary, p, None)?;
    let via = graph.add_node(NodeKind::Identity, q, None)?;
    let output = graph.add_node(NodeKind::Boundary, r, None)?;
    graph.add_edge(input, via, EdgeKind::Transport)?;
    graph.add_edge(via, output, EdgeKind::Transport)?;
    graph.set_boundaries(vec![input], vec![output])?;
    let before = wire_cost(&graph)?;
    let trace = simplify(&mut graph, &RuleId::GEOMETRIC, 8, Verification::default())?;
    let after = wire_cost(&graph)?;
    println!(
        "Approximate realization cost: {} -> {}",
        before.value, after.value
    );
    for step in trace.steps {
        println!(
            "{}: {:?}; {:?}",
            step.rule.as_str(),
            step.semantics,
            step.cost.relation
        );
    }
    assert_eq!(after.value, 2.);
    Ok(())
}
