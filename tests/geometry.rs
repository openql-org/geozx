// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

use geozx::rewrite::*;
use geozx::*;

fn space(points: &[&[f64]]) -> (EuclideanSpace, Vec<SiteId>) {
    let dimension = points.first().map_or(0, |p| p.len());
    let mut space = EuclideanSpace::new(dimension);
    let sites = if dimension == 0 {
        vec![space.standard_site().unwrap(); points.len()]
    } else {
        points
            .iter()
            .map(|p| space.add_site(Point::new(p.to_vec()).unwrap()).unwrap())
            .collect()
    };
    (space, sites)
}
fn close(a: f64, b: f64) {
    assert!(
        (a - b).abs() <= 1e-12 * (1. + a.abs().max(b.abs())),
        "{a} != {b}"
    );
}
fn eval(graph: &Graph) -> Matrix {
    evaluate(graph, EvaluationLimits::default()).unwrap()
}
fn transport_path(points: &[&[f64]], reverse: usize) -> (Graph, NodeId) {
    let (space, sites) = space(points);
    let mut graph = Graph::new(space);
    let a = graph.add_node(NodeKind::Boundary, sites[0], None).unwrap();
    let via = graph.add_node(NodeKind::Identity, sites[1], None).unwrap();
    let b = graph.add_node(NodeKind::Boundary, sites[2], None).unwrap();
    for (j, [x, y]) in [[a, via], [via, b]].into_iter().enumerate() {
        let [x, y] = if reverse & (1 << j) == 0 {
            [x, y]
        } else {
            [y, x]
        };
        graph.add_edge(x, y, EdgeKind::Transport).unwrap();
    }
    graph.set_boundaries(vec![a], vec![b]).unwrap();
    (graph, via)
}
#[test]
fn euclidean_distance_covers_zero_one_two_and_three_dimensions() {
    for (points, expected) in [
        (vec![vec![], vec![]], 0.),
        (vec![vec![-3.], vec![1.]], 4.),
        (vec![vec![0., 0.], vec![3., 4.]], 5.),
        (vec![vec![1., 2., 3.], vec![4., 6., 15.]], 13.),
    ] {
        let refs: Vec<_> = points.iter().map(Vec::as_slice).collect();
        let (space, s) = space(&refs);
        close(space.distance(s[0], s[1]).unwrap(), expected);
        close(space.distance(s[1], s[0]).unwrap(), expected);
        assert_eq!(space.distance(s[0], s[0]), Ok(0.));
    }
    let (original, s) = space(&[&[-2., 3.], &[4., -5.]]);
    let (scaled, t) = space(&[&[-6., 9.], &[12., -15.]]);
    close(
        scaled.distance(t[0], t[1]).unwrap(),
        3. * original.distance(s[0], s[1]).unwrap(),
    );
    let empty = EuclideanSpace::new(2);
    assert_eq!(empty.distance(s[0], s[1]), Err(Error::UnknownSite));
    let mut one = EuclideanSpace::new(2);
    one.add_site(Point::new(vec![0., 0.]).unwrap()).unwrap();
    assert_eq!(one.distance(s[0], s[1]), Err(Error::UnknownSite));
}
#[test]
fn distances_are_stable_for_large_values_and_report_range_overflow() {
    let (s, p) = space(&[&[0., 0.], &[1e200, 1e200]]);
    close(s.distance(p[0], p[1]).unwrap() / 1e200, 2f64.sqrt());
    let (s, p) = space(&[&[f64::MAX], &[-f64::MAX]]);
    assert_eq!(s.distance(p[0], p[1]), Err(Error::GeometryOverflow));
    let (s, p) = space(&[&[0., 0.], &[f64::MAX, f64::MAX]]);
    assert_eq!(s.distance(p[0], p[1]), Err(Error::GeometryOverflow));
}
#[test]
fn realization_cost_counts_parallel_transports_but_not_local_operations_or_layout() {
    let (s, p) = space(&[&[0., 0.], &[3., 4.]]);
    let mut graph = Graph::new(s);
    let a = graph
        .add_node(NodeKind::ZSpider, p[0], Some(RationalPhase::ZERO))
        .unwrap();
    let b = graph
        .add_node(NodeKind::XSpider, p[1], Some(RationalPhase::ZERO))
        .unwrap();
    graph.add_edge(a, b, EdgeKind::Transport).unwrap();
    graph.add_edge(a, b, EdgeKind::Transport).unwrap();
    graph.add_edge(a, a, EdgeKind::Hadamard).unwrap();
    assert_eq!(
        wire_cost(&graph).unwrap(),
        WireCost {
            value: 10.,
            transport_count: 2
        }
    );
    graph
        .set_layout(a, Some(LayoutPoint::new(1e100, -1e100).unwrap()))
        .unwrap();
    assert_eq!(wire_cost(&graph).unwrap().value, 10.);
    let mut invalid = Graph::default();
    let site = invalid.space().standard_site().unwrap();
    invalid.add_node(NodeKind::Identity, site, None).unwrap();
    assert_eq!(
        wire_cost(&invalid),
        Err(Error::InvalidArity {
            expected: 2,
            actual: 0
        })
    );
    assert_eq!(
        wire_cost(&Graph::default()).unwrap(),
        WireCost {
            value: 0.,
            transport_count: 0
        }
    );
}
#[test]
fn realization_cost_reports_sum_overflow() {
    let (s, p) = space(&[&[0.], &[f64::MAX]]);
    let mut graph = Graph::new(s);
    let a = graph
        .add_node(NodeKind::ZSpider, p[0], Some(RationalPhase::ZERO))
        .unwrap();
    let b = graph
        .add_node(NodeKind::ZSpider, p[1], Some(RationalPhase::ZERO))
        .unwrap();
    graph.add_edge(a, b, EdgeKind::Transport).unwrap();
    graph.add_edge(a, b, EdgeKind::Transport).unwrap();
    assert_eq!(wire_cost(&graph), Err(Error::GeometryOverflow));
}
#[test]
fn direct_transport_preserves_exact_semantics_and_uses_triangle_certificate() {
    for reverse in 0..4 {
        let (mut graph, via) = transport_path(&[&[0., 0.], &[1., 1.], &[2., 0.]], reverse);
        graph.multiply_scalar(Cyclotomic8::omega(1)).unwrap();
        let before = eval(&graph);
        let before_space = graph.space().clone();
        let cost_before = wire_cost(&graph).unwrap().value;
        let ends = (graph.inputs().to_vec(), graph.outputs().to_vec());
        let candidate = find_matches(&graph, RuleId::TransportDirect)
            .unwrap()
            .remove(0);
        let report = apply(&mut graph, &candidate, Verification::default()).unwrap();
        assert_eq!(report.rule.as_str(), "GEO_TRANSPORT_DIRECT");
        assert_eq!(
            report.cost.relation,
            CostRelation::TriangleInequality {
                via: before_space.sites().nth(1).unwrap().0
            }
        );
        assert_eq!(report.cost.removed.len(), 2);
        assert_eq!(report.cost.added.len(), 1);
        assert_eq!(report.removed_nodes, vec![via]);
        assert_eq!(report.removed_edges.len(), 2);
        assert_eq!(report.added_edges.len(), 1);
        assert_eq!(
            (graph.inputs(), graph.outputs()),
            (&ends.0[..], &ends.1[..])
        );
        assert_eq!(report.scalar_before, report.scalar_after);
        assert_eq!(report.semantics, SemanticVerification::Exact);
        assert_eq!(eval(&graph), before);
        assert_eq!(graph.space(), &before_space);
        close(cost_before, 2. * 2f64.sqrt());
        assert_eq!(wire_cost(&graph).unwrap().value, 2.);
    }
}
#[test]
fn direct_transport_handles_collinear_equal_cost_and_zero_dimensional_reduction() {
    for points in [
        vec![vec![0.], vec![1.], vec![2.]],
        vec![vec![], vec![], vec![]],
        vec![vec![0., 0., 0.], vec![1., 0., 0.], vec![2., 0., 0.]],
    ] {
        let refs: Vec<_> = points.iter().map(Vec::as_slice).collect();
        let (mut graph, _) = transport_path(&refs, 0);
        let before = wire_cost(&graph).unwrap().value;
        let semantics = eval(&graph);
        let report = simplify(&mut graph, &RuleId::GEOMETRIC, 5, Verification::default()).unwrap();
        assert_eq!(report.stop, StopReason::NoMatch);
        close(wire_cost(&graph).unwrap().value, before);
        assert_eq!(eval(&graph), semantics);
        if points[0].is_empty() {
            assert_eq!(report.steps.len(), 2);
            assert_eq!(graph.edges().next().unwrap().1.kind, EdgeKind::Plain);
        }
    }
}
#[test]
fn returning_to_the_same_site_produces_a_loop_without_losing_scalar() {
    let (s, p) = space(&[&[0.], &[1.]]);
    let mut graph = Graph::new(s);
    let a = graph
        .add_node(
            NodeKind::ZSpider,
            p[0],
            Some(RationalPhase::new(1, 4).unwrap()),
        )
        .unwrap();
    let via = graph.add_node(NodeKind::Identity, p[1], None).unwrap();
    graph.add_edge(a, via, EdgeKind::Transport).unwrap();
    graph.add_edge(via, a, EdgeKind::Transport).unwrap();
    let before = eval(&graph);
    let candidate = find_matches(&graph, RuleId::TransportDirect)
        .unwrap()
        .remove(0);
    apply(&mut graph, &candidate, Verification::default()).unwrap();
    let (_, e) = graph.edges().next().unwrap();
    assert_eq!(e.endpoints, [a, a]);
    assert_eq!(e.kind, EdgeKind::Transport);
    assert_eq!(wire_cost(&graph).unwrap().value, 0.);
    assert_eq!(eval(&graph), before);
    let report = simplify(&mut graph, &RuleId::GEOMETRIC, 2, Verification::default()).unwrap();
    assert_eq!(report.steps[0].rule, RuleId::TransportIdentity);
    assert_eq!(eval(&graph), before);
}
#[test]
fn local_transport_identity_retains_edge_ids_and_rejects_distinct_coincident_sites() {
    for self_loop in [false, true] {
        let mut graph = Graph::default();
        let p = graph.space().standard_site().unwrap();
        let a = graph
            .add_node(
                NodeKind::ZSpider,
                p,
                Some(RationalPhase::new(1, 4).unwrap()),
            )
            .unwrap();
        let b = if self_loop {
            a
        } else {
            graph
                .add_node(NodeKind::XSpider, p, Some(RationalPhase::ZERO))
                .unwrap()
        };
        let edge = graph.add_edge(a, b, EdgeKind::Transport).unwrap();
        let before = eval(&graph);
        let candidate = find_matches(&graph, RuleId::TransportIdentity)
            .unwrap()
            .remove(0);
        let report = apply(&mut graph, &candidate, Verification::default()).unwrap();
        assert_eq!(graph.edge(edge).unwrap().kind, EdgeKind::Plain);
        assert_eq!(report.cost.relation, CostRelation::ZeroLengthRemoval);
        assert_eq!(report.cost.removed.len(), 1);
        assert!(report.cost.added.is_empty());
        assert_eq!(eval(&graph), before);
    }
    let (mut graph, _) = transport_path(&[&[0.], &[0.], &[0.]], 0);
    assert_eq!(wire_cost(&graph).unwrap().value, 0.);
    assert!(
        find_matches(&graph, RuleId::TransportIdentity)
            .unwrap()
            .is_empty()
    );
    let before = graph.clone();
    let report = simplify(
        &mut graph,
        &[RuleId::TransportIdentity],
        5,
        Verification::default(),
    )
    .unwrap();
    assert!(report.steps.is_empty());
    assert_eq!(graph, before);
}
#[test]
fn transport_rules_leave_intervening_operations_and_mixed_edges_untouched() {
    let (s, p) = space(&[&[0.], &[1.], &[2.]]);
    let mut graph = Graph::new(s);
    let a = graph
        .add_node(NodeKind::ZSpider, p[0], Some(RationalPhase::ZERO))
        .unwrap();
    let b = graph
        .add_node(NodeKind::ZSpider, p[1], Some(RationalPhase::ZERO))
        .unwrap();
    let c = graph
        .add_node(NodeKind::ZSpider, p[2], Some(RationalPhase::ZERO))
        .unwrap();
    graph.add_edge(a, b, EdgeKind::Transport).unwrap();
    graph.add_edge(b, c, EdgeKind::Transport).unwrap();
    assert!(
        find_matches(&graph, RuleId::TransportDirect)
            .unwrap()
            .is_empty()
    );
    let mut graph = Graph::default();
    let p = graph.space().standard_site().unwrap();
    let a = graph.add_node(NodeKind::Identity, p, None).unwrap();
    graph.add_edge(a, a, EdgeKind::Transport).unwrap();
    assert!(
        find_matches(&graph, RuleId::TransportDirect)
            .unwrap()
            .is_empty()
    );
    let mut graph = Graph::default();
    let p = graph.space().standard_site().unwrap();
    let a = graph.add_node(NodeKind::Identity, p, None).unwrap();
    let b = graph
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    graph.add_edge(a, b, EdgeKind::Transport).unwrap();
    graph.add_edge(a, b, EdgeKind::Plain).unwrap();
    assert!(
        find_matches(&graph, RuleId::TransportDirect)
            .unwrap()
            .is_empty()
    );
}
#[test]
fn geometry_forgetting_is_an_explicit_quotient_preserving_tensor_and_ids() {
    let (mut graph, _) = transport_path(&[&[-1., 0.], &[0., 1.], &[3., 4.]], 1);
    graph.multiply_scalar(Cyclotomic8::omega(5)).unwrap();
    let node = graph.inputs()[0];
    graph
        .set_layout(node, Some(LayoutPoint::new(10., 20.).unwrap()))
        .unwrap();
    let ids: Vec<_> = graph.edges().map(|(id, _)| id).collect();
    let ordinary = graph.forget_geometry().unwrap();
    assert_eq!(ordinary.space().dimension(), 0);
    assert_eq!(ordinary.space().sites().count(), 1);
    assert_eq!(ordinary.inputs(), graph.inputs());
    assert_eq!(ordinary.outputs(), graph.outputs());
    assert_eq!(
        ordinary.node(node).unwrap().layout,
        graph.node(node).unwrap().layout
    );
    assert_eq!(ordinary.edges().map(|(id, _)| id).collect::<Vec<_>>(), ids);
    assert!(ordinary.edges().all(|(_, e)| e.kind == EdgeKind::Plain));
    assert_eq!(eval(&ordinary), eval(&graph));
    assert_eq!(wire_cost(&ordinary).unwrap().value, 0.);
    assert_eq!(ordinary.forget_geometry().unwrap(), ordinary);
}
#[test]
fn placing_ordinary_zx_at_a_site_has_a_syntactic_left_inverse() {
    let mut ordinary = Graph::default();
    let p = ordinary.space().standard_site().unwrap();
    let a = ordinary.add_node(NodeKind::Boundary, p, None).unwrap();
    let z = ordinary
        .add_node(
            NodeKind::ZSpider,
            p,
            Some(RationalPhase::new(1, 4).unwrap()),
        )
        .unwrap();
    let b = ordinary.add_node(NodeKind::Boundary, p, None).unwrap();
    ordinary.add_edge(a, z, EdgeKind::Plain).unwrap();
    ordinary.add_edge(z, b, EdgeKind::Hadamard).unwrap();
    ordinary.set_boundaries(vec![a], vec![b]).unwrap();
    ordinary.multiply_scalar(Cyclotomic8::omega(2)).unwrap();
    let (s, p) = space(&[&[-1., 2.], &[3., 4.]]);
    let placed = ordinary.embed_at(s.clone(), p[1]).unwrap();
    assert!(placed.nodes().all(|(_, n)| n.site == p[1]));
    assert_eq!(placed.forget_geometry().unwrap(), ordinary);
    assert_eq!(eval(&placed), eval(&ordinary));
    assert_eq!(wire_cost(&placed).unwrap().value, 0.);
    assert_eq!(
        placed.embed_at(s.clone(), p[0]),
        Err(Error::ExpectedOrdinaryZx)
    );
    assert_eq!(
        ordinary.embed_at(EuclideanSpace::new(2), p[0]),
        Err(Error::UnknownSite)
    );
    let mut with_transport = Graph::default();
    let q = with_transport.space().standard_site().unwrap();
    let a = with_transport
        .add_node(NodeKind::ZSpider, q, Some(RationalPhase::ZERO))
        .unwrap();
    with_transport.add_edge(a, a, EdgeKind::Transport).unwrap();
    assert_eq!(
        with_transport.embed_at(s, p[0]),
        Err(Error::ExpectedOrdinaryZx)
    );
}
#[test]
fn canonical_isometric_embedding_keeps_cost_sites_layout_and_semantics() {
    let (mut graph, via) = transport_path(&[&[-2.], &[1.], &[5.]], 3);
    let layout = LayoutPoint::new(2., 9.).unwrap();
    graph.set_layout(via, Some(layout)).unwrap();
    for dimension in [1, 2, 3, 5] {
        let embedded = graph.isometric_embed(dimension).unwrap();
        assert_eq!(embedded.space().dimension(), dimension);
        assert_eq!(embedded.node(via).unwrap().layout, Some(layout));
        assert_eq!(embedded.inputs(), graph.inputs());
        assert_eq!(embedded.outputs(), graph.outputs());
        assert_eq!(wire_cost(&embedded).unwrap(), wire_cost(&graph).unwrap());
        assert_eq!(eval(&embedded), eval(&graph));
        for ((id, p), (other_id, q)) in graph.space().sites().zip(embedded.space().sites()) {
            assert_eq!(id, other_id);
            assert_eq!(p.coordinates()[0], q.coordinates()[0]);
            assert!(q.coordinates()[1..].iter().all(|&x| x == 0.));
        }
    }
    let higher = graph.isometric_embed(3).unwrap();
    assert_eq!(
        higher.isometric_embed(2),
        Err(Error::InvalidEmbeddingDimension {
            source: 3,
            target: 2
        })
    );
    let zero = Graph::default();
    let embedded = zero.isometric_embed(3).unwrap();
    assert_eq!(embedded.space().sites().count(), 1);
    assert_eq!(wire_cost(&embedded).unwrap().value, 0.);
}

#[test]
fn transport_sum_retains_many_small_lengths_after_a_large_length() {
    let mut space = EuclideanSpace::new(1);
    let p = space.add_site(Point::new(vec![0.]).unwrap()).unwrap();
    let far = space.add_site(Point::new(vec![1e16]).unwrap()).unwrap();
    let near = space.add_site(Point::new(vec![1.]).unwrap()).unwrap();
    let mut g = Graph::new(space);
    let a = g
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let b = g
        .add_node(NodeKind::ZSpider, far, Some(RationalPhase::ZERO))
        .unwrap();
    let c = g
        .add_node(NodeKind::ZSpider, near, Some(RationalPhase::ZERO))
        .unwrap();
    g.add_edge(a, b, EdgeKind::Transport).unwrap();
    for _ in 0..16 {
        g.add_edge(a, c, EdgeKind::Transport).unwrap();
    }
    assert_eq!(
        wire_cost(&g).unwrap().value,
        10_000_000_000_000_016u64 as f64
    );
}
