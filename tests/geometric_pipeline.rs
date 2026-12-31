// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use geozx::{geometry::*, quantitative::*, rewrite::*, spectrum::*, *};
fn fixture() -> (EuclideanSpace, Vec<SiteId>) {
    let mut s = EuclideanSpace::new(2);
    let h = 3f64.sqrt() / 2.;
    let p = [[0., 0.], [1., 0.], [0.5, h], [0.5, h / 3.]]
        .into_iter()
        .map(|x| s.add_site(Point::new(x.to_vec()).unwrap()).unwrap())
        .collect();
    (s, p)
}
fn ghz(s: &EuclideanSpace, p: &[SiteId], hub: SiteId) -> Graph {
    let mut g = Graph::new(s.clone());
    let z = g
        .add_node(NodeKind::ZSpider, hub, Some(RationalPhase::ZERO))
        .unwrap();
    let mut outputs = vec![];
    for &site in &p[..3] {
        let b = g.add_node(NodeKind::Boundary, site, None).unwrap();
        g.add_edge(
            z,
            b,
            if site == hub {
                EdgeKind::Plain
            } else {
                EdgeKind::Transport
            },
        )
        .unwrap();
        outputs.push(b);
    }
    g.set_boundaries(vec![], outputs).unwrap();
    g
}
#[test]
fn ghz_hub_moves_from_corner_to_center_with_a_strict_interval_certificate() {
    let (s, p) = fixture();
    let mut g = ghz(&s, &p, p[0]);
    let source = g.clone();
    assert_eq!(wire_cost(&g).unwrap().value, 2.);
    let report = simplify_nonincreasing(
        &mut g,
        &RuleId::ALL,
        100,
        EvaluationLimits::default(),
        NumericalPolicy::default(),
    )
    .unwrap();
    assert_eq!(report.steps.len(), 1);
    assert_eq!(report.steps[0].rewrite.rule, RuleId::Relocate);
    assert!(matches!(
        report.steps[0].certificate,
        CostRelation::IntervalBound { .. }
    ));
    assert!((wire_cost(&g).unwrap().value - 3f64.sqrt()).abs() < 1e-12);
    assert_eq!(
        semantic_equal(&source, &g, EvaluationLimits::default()).unwrap(),
        SemanticRelation::Equal
    );
    let estimate = PlacedState::from_graph(&g, RankLimits::default())
        .unwrap()
        .estimate(SpectrumOptions::default())
        .unwrap();
    assert!((estimate.value - 1.5).abs() < 1e-4);
}
#[test]
fn a_t_gate_between_return_transports_moves_home_without_losing_phase() {
    let (s, p) = fixture();
    let mut g = Graph::new(s);
    let a = g.add_node(NodeKind::Boundary, p[0], None).unwrap();
    let z = g
        .add_node(
            NodeKind::ZSpider,
            p[1],
            Some(RationalPhase::new(1, 4).unwrap()),
        )
        .unwrap();
    let b = g.add_node(NodeKind::Boundary, p[0], None).unwrap();
    g.add_edge(a, z, EdgeKind::Transport).unwrap();
    g.add_edge(z, b, EdgeKind::Transport).unwrap();
    g.set_boundaries(vec![a], vec![b]).unwrap();
    let before = evaluate(&g, EvaluationLimits::default()).unwrap();
    let report = simplify_nonincreasing(
        &mut g,
        &RuleId::ALL,
        10,
        EvaluationLimits::default(),
        NumericalPolicy::default(),
    )
    .unwrap();
    assert_eq!(report.steps.len(), 1);
    assert_eq!(wire_cost(&g).unwrap().value, 0.);
    assert_eq!(
        g.node(z).unwrap().phase,
        Some(RationalPhase::new(1, 4).unwrap())
    );
    assert_eq!(evaluate(&g, EvaluationLimits::default()).unwrap(), before);
}
#[test]
fn compatible_composition_merges_only_identical_site_registries_and_keeps_sources() {
    let (s, p) = fixture();
    let a = ghz(&s, &p, p[0]);
    let mut extra = s.clone();
    let new = extra.add_site(Point::new(vec![9., 9.]).unwrap()).unwrap();
    let b = ghz(&extra, &p, p[3]);
    let before = (a.clone(), b.clone());
    assert_eq!(a.tensor(&b), Err(Error::SpaceMismatch));
    let joined = a.tensor_compatible(&b).unwrap();
    assert!(joined.space().site(new).is_ok());
    assert_eq!(joined.outputs().len(), 6);
    assert_eq!((a, b), before);
    let mut conflict = EuclideanSpace::new(2);
    conflict
        .add_site(Point::new(vec![1., 2.]).unwrap())
        .unwrap();
    assert_eq!(s.merged(&conflict), Err(Error::SpaceMismatch));
    assert_eq!(s.merged(&EuclideanSpace::new(1)), Err(Error::SpaceMismatch));
    let mut one = Graph::new(s.clone());
    let input = one.add_node(NodeKind::Boundary, p[0], None).unwrap();
    let output = one.add_node(NodeKind::Boundary, p[0], None).unwrap();
    one.add_edge(input, output, EdgeKind::Plain).unwrap();
    one.set_boundaries(vec![input], vec![output]).unwrap();
    let mut two = Graph::new(extra);
    let input = two.add_node(NodeKind::Boundary, p[0], None).unwrap();
    let output = two.add_node(NodeKind::Boundary, p[0], None).unwrap();
    two.add_edge(input, output, EdgeKind::Plain).unwrap();
    two.set_boundaries(vec![input], vec![output]).unwrap();
    assert_eq!(
        evaluate(
            &one.compose_compatible(&two).unwrap(),
            EvaluationLimits::default()
        )
        .unwrap()
        .get(0, 0),
        Some(Cyclotomic8::ONE)
    );
}
#[test]
fn explicit_hub_strategy_handles_multisite_circuits_and_restores_interfaces() {
    let (space, p) = fixture();
    let mut c = geozx::circuit::Circuit::new(space, vec![p[0], p[1]]).unwrap();
    c.append(geozx::circuit::Gate::H(0)).unwrap();
    c.move_qubit(0, p[1]).unwrap();
    c.append(geozx::circuit::Gate::Cnot {
        control: 0,
        target: 1,
    })
    .unwrap();
    c.move_qubit(0, p[0]).unwrap();
    let source = c.into_graph();
    let mut located =
        geozx::geometric::normalize_at(&source, p[3], Default::default(), Verification::default())
            .unwrap();
    assert_eq!(
        semantic_equal(
            &source,
            &located.to_graph().unwrap(),
            EvaluationLimits::default()
        )
        .unwrap(),
        SemanticRelation::Equal
    );
    located.reduce(100, Verification::default()).unwrap();
    assert!(matches!(
        located.find_gflow(Default::default()).unwrap(),
        geozx::gflow::GFlowSearch::Found(_)
    ));
    let labels = geozx::pauli_flow::xy_measurements(located.logical(), Default::default()).unwrap();
    assert!(matches!(
        located
            .find_pauli_flow(&labels, Default::default())
            .unwrap(),
        geozx::pauli_flow::PauliFlowSearch::Found(_)
    ));
    let result = located.extract(Default::default()).unwrap();
    assert!(!result.logical().gates().is_empty());
    assert_eq!(
        semantic_equal(
            &source,
            &result.to_graph().unwrap(),
            EvaluationLimits::default()
        )
        .unwrap(),
        SemanticRelation::Equal
    );
}

#[test]
fn hub_strategy_tracks_unverified_reduction_and_preserves_local_boundaries() {
    let (s, p) = fixture();
    let mut g = Graph::new(s);
    let z = g
        .add_node(
            NodeKind::ZSpider,
            p[0],
            Some(RationalPhase::new(1, 2).unwrap()),
        )
        .unwrap();
    let b = g.add_node(NodeKind::Boundary, p[0], None).unwrap();
    let end = g
        .add_node(NodeKind::ZSpider, p[0], Some(RationalPhase::ZERO))
        .unwrap();
    g.add_edge(z, end, EdgeKind::Hadamard).unwrap();
    g.add_edge(end, b, EdgeKind::Plain).unwrap();
    g.set_boundaries(vec![], vec![b]).unwrap();
    let mut located =
        geozx::geometric::normalize_at(&g, p[0], Default::default(), Verification::NotRequested)
            .unwrap();
    let report = located.reduce(1, Verification::NotRequested).unwrap();
    assert_eq!(report.steps.len(), 1);
    assert_eq!(located.semantics, SemanticVerification::NotRequested);
    assert_eq!(located.to_graph().unwrap().node(b).unwrap().site, p[0]);
    let mut unsupported = g.clone();
    assert_eq!(
        unsupported.relocate_node(z, p[1]),
        Err(Error::InvalidGraphRewrite)
    );
    assert_eq!(unsupported, g);
    assert!(find_matches(&g, RuleId::Relocate).unwrap().is_empty());
    let mut huge = EuclideanSpace::new(1);
    let a = huge.add_site(Point::new(vec![f64::MAX]).unwrap()).unwrap();
    let b = huge.add_site(Point::new(vec![-f64::MAX]).unwrap()).unwrap();
    let mut graph = Graph::new(huge);
    let x = graph
        .add_node(NodeKind::ZSpider, a, Some(RationalPhase::ZERO))
        .unwrap();
    let y = graph.add_node(NodeKind::Boundary, b, None).unwrap();
    graph.add_edge(x, y, EdgeKind::Transport).unwrap();
    graph.set_boundaries(vec![], vec![y]).unwrap();
    assert!(find_matches(&graph, RuleId::Relocate).unwrap().is_empty());
}
