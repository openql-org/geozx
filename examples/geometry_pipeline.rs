// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Move the hub of a GHZ state on a triangle to the center, and compare the transport cost with
//! the cut-rank functional.
use geozx::{
    quantitative::{NumericalPolicy, simplify_nonincreasing},
    rewrite::RuleId,
    spectrum::{PlacedState, SpectrumOptions},
    *,
};
fn main() -> Result<()> {
    let mut space = EuclideanSpace::new(2);
    let h = 3f64.sqrt() / 2.;
    let sites = [[0., 0.], [1., 0.], [0.5, h], [0.5, h / 3.]]
        .into_iter()
        .map(|p| space.add_site(Point::new(p.to_vec())?))
        .collect::<Result<Vec<_>>>()?;
    let mut graph = Graph::new(space);
    let hub = graph.add_node(NodeKind::ZSpider, sites[0], Some(RationalPhase::ZERO))?;
    let mut outputs = vec![];
    for &site in &sites[..3] {
        let b = graph.add_node(NodeKind::Boundary, site, None)?;
        graph.add_edge(
            hub,
            b,
            if site == sites[0] {
                EdgeKind::Plain
            } else {
                EdgeKind::Transport
            },
        )?;
        outputs.push(b);
    }
    graph.set_boundaries(vec![], outputs)?;
    let before = wire_cost(&graph)?.value;
    let report = simplify_nonincreasing(
        &mut graph,
        &RuleId::ALL,
        100,
        EvaluationLimits::default(),
        NumericalPolicy::default(),
    )?;
    let state = PlacedState::from_graph(&graph, RankLimits::default())?;
    println!(
        "Moves: {}; realization cost {:.6} -> {:.6}; cut functional {:.6}.",
        report.steps.len(),
        before,
        wire_cost(&graph)?.value,
        state.estimate(SpectrumOptions::default())?.value
    );
    assert_eq!(report.steps.len(), 1);
    assert!((wire_cost(&graph)?.value - 3f64.sqrt()).abs() < 1e-12);
    Ok(())
}
