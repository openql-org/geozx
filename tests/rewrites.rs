// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

#[path = "common/random.rs"]
mod random;
use geozx::rewrite::*;
use geozx::*;
use random::Random;

fn phase(j: i128) -> RationalPhase {
    RationalPhase::new(j, 4).unwrap()
}
fn eval(graph: &Graph) -> Matrix {
    evaluate(graph, EvaluationLimits::default()).unwrap()
}
fn spider(graph: &mut Graph, kind: NodeKind, p: RationalPhase) -> NodeId {
    graph
        .add_node(kind, graph.space().standard_site().unwrap(), Some(p))
        .unwrap()
}
fn boundary(graph: &mut Graph) -> NodeId {
    graph
        .add_node(
            NodeKind::Boundary,
            graph.space().standard_site().unwrap(),
            None,
        )
        .unwrap()
}
fn first(graph: &Graph, rule: RuleId) -> RewriteMatch {
    find_matches(graph, rule)
        .unwrap()
        .into_iter()
        .next()
        .unwrap()
}
fn boundary_sites(graph: &Graph) -> Vec<(NodeId, SiteId)> {
    let ends = graph.inputs().iter().chain(graph.outputs());
    ends.map(|&id| (id, graph.node(id).unwrap().site)).collect()
}
fn apply_checked(graph: &mut Graph, rule: RuleId) -> RewriteReport {
    let before = eval(graph);
    let ends = boundary_sites(graph);
    let candidate = first(graph, rule);
    check_preconditions(graph, &candidate).unwrap();
    let report = apply(graph, &candidate, Verification::default()).unwrap();
    graph.validate().unwrap();
    assert_eq!(before, eval(graph));
    assert_eq!(report.semantics, SemanticVerification::Exact);
    assert_eq!(ends, boundary_sites(graph));
    assert_eq!(
        (&report.cost.removed, &report.cost.added),
        (&vec![], &vec![])
    );
    assert_eq!(report.numerical_tolerance, None);
    report
}
fn pair(
    kind: NodeKind,
    a: RationalPhase,
    b: RationalPhase,
    left: EdgeKind,
    right: EdgeKind,
) -> (Graph, NodeId, NodeId, EdgeId) {
    let mut g = Graph::default();
    let a = spider(&mut g, kind, a);
    let b = spider(&mut g, kind, b);
    let input = boundary(&mut g);
    let output = boundary(&mut g);
    let edge = g.add_edge(a, b, EdgeKind::Plain).unwrap();
    g.add_edge(input, a, left).unwrap();
    g.add_edge(b, output, right).unwrap();
    g.set_boundaries(vec![input], vec![output]).unwrap();
    (g, a, b, edge)
}
#[test]
fn fusion_exhausts_clifford_t_phases_and_outer_edge_kinds() {
    for (kind, rule) in [
        (NodeKind::ZSpider, RuleId::ZFusion),
        (NodeKind::XSpider, RuleId::XFusion),
    ] {
        for a in 0..8 {
            for b in 0..8 {
                for left in [EdgeKind::Plain, EdgeKind::Hadamard] {
                    for right in [EdgeKind::Plain, EdgeKind::Hadamard] {
                        let (mut g, keep, remove, join) =
                            pair(kind, phase(a), phase(b), left, right);
                        g.multiply_scalar(Cyclotomic8::omega(3)).unwrap();
                        let edges: Vec<_> = g
                            .edges()
                            .filter(|(id, _)| *id != join)
                            .map(|(id, _)| id)
                            .collect();
                        let report = apply_checked(&mut g, rule);
                        assert_eq!(g.node(keep).unwrap().phase, Some(phase(a + b)));
                        assert_eq!(g.node(remove), Err(Error::UnknownNode));
                        for id in edges {
                            assert!(g.edge(id).is_ok());
                        }
                        assert_eq!(report.removed_nodes, vec![remove]);
                        assert_eq!(report.removed_edges, vec![join]);
                        assert!(report.added_edges.is_empty());
                        assert_eq!(report.scalar_before, report.scalar_after);
                    }
                }
            }
        }
    }
}
#[test]
fn closed_fusion_keeps_the_nullary_spider_and_scalar() {
    for (kind, rule) in [
        (NodeKind::ZSpider, RuleId::ZFusion),
        (NodeKind::XSpider, RuleId::XFusion),
    ] {
        for b in 0..8 {
            let mut g = Graph::default();
            let a = spider(&mut g, kind, phase(1));
            let b = spider(&mut g, kind, phase(b));
            g.add_edge(a, b, EdgeKind::Plain).unwrap();
            apply_checked(&mut g, rule);
            assert_eq!(g.nodes().count(), 1);
            assert_eq!(g.edges().count(), 0);
            assert_eq!(g.scalar(), Cyclotomic8::ONE);
        }
    }
}
#[test]
fn identity_reconnects_all_local_edge_combinations() {
    for kind in [NodeKind::ZSpider, NodeKind::XSpider, NodeKind::Identity] {
        for left in [EdgeKind::Plain, EdgeKind::Hadamard] {
            for right in [EdgeKind::Plain, EdgeKind::Hadamard] {
                let mut g = Graph::default();
                let p = g.space().standard_site().unwrap();
                let v = g
                    .add_node(
                        kind,
                        p,
                        if kind == NodeKind::Identity {
                            None
                        } else {
                            Some(RationalPhase::ZERO)
                        },
                    )
                    .unwrap();
                let input = boundary(&mut g);
                let output = boundary(&mut g);
                let e = g.add_edge(input, v, left).unwrap();
                let f = g.add_edge(v, output, right).unwrap();
                g.set_boundaries(vec![input], vec![output]).unwrap();
                let report = apply_checked(&mut g, RuleId::Identity);
                assert_eq!(report.removed_nodes, vec![v]);
                assert_eq!(report.removed_edges, vec![e, f]);
                assert_eq!(report.added_edges.len(), 1);
                let (new_id, edge) = g.edges().next().unwrap();
                assert!(new_id.index() > f.index());
                assert_eq!(
                    edge.kind,
                    if left == right {
                        EdgeKind::Plain
                    } else {
                        EdgeKind::Hadamard
                    }
                );
            }
        }
    }
}
#[test]
fn identity_preserves_closed_loop_scalars_and_reconnects_to_self_loops() {
    for kind in [NodeKind::ZSpider, NodeKind::XSpider, NodeKind::Identity] {
        let mut g = Graph::default();
        let p = g.space().standard_site().unwrap();
        let v = g
            .add_node(
                kind,
                p,
                if kind == NodeKind::Identity {
                    None
                } else {
                    Some(RationalPhase::ZERO)
                },
            )
            .unwrap();
        g.add_edge(v, v, EdgeKind::Plain).unwrap();
        g.multiply_scalar(Cyclotomic8::omega(1)).unwrap();
        let report = apply_checked(&mut g, RuleId::Identity);
        assert_eq!(g.nodes().count(), 0);
        assert_eq!(g.edges().count(), 0);
        assert_eq!(
            report.scalar_after,
            Cyclotomic8::omega(1)
                .checked_mul(Cyclotomic8::integer(2))
                .unwrap()
        );
    }
    for k in [EdgeKind::Plain, EdgeKind::Hadamard] {
        let mut g = Graph::default();
        let a = spider(&mut g, NodeKind::ZSpider, RationalPhase::ZERO);
        let b = spider(&mut g, NodeKind::XSpider, phase(1));
        g.add_edge(a, b, EdgeKind::Plain).unwrap();
        g.add_edge(a, b, k).unwrap();
        apply_checked(&mut g, RuleId::Identity);
        let (_, edge) = g.edges().next().unwrap();
        assert_eq!(edge.endpoints, [b, b]);
        assert_eq!(edge.kind, k);
    }
}
#[test]
fn hh_reconnects_edges_and_preserves_closed_components() {
    for shared in [false, true] {
        for left in [EdgeKind::Plain, EdgeKind::Hadamard] {
            for right in [EdgeKind::Plain, EdgeKind::Hadamard] {
                let mut g = Graph::default();
                let p = g.space().standard_site().unwrap();
                let a = g.add_node(NodeKind::Hadamard, p, None).unwrap();
                let b = g.add_node(NodeKind::Hadamard, p, None).unwrap();
                g.add_edge(a, b, EdgeKind::Plain).unwrap();
                let input;
                let output;
                if shared {
                    input = spider(&mut g, NodeKind::ZSpider, phase(1));
                    output = input;
                } else {
                    input = boundary(&mut g);
                    output = boundary(&mut g);
                    g.set_boundaries(vec![input], vec![output]).unwrap();
                }
                g.add_edge(input, a, left).unwrap();
                g.add_edge(b, output, right).unwrap();
                let report = apply_checked(&mut g, RuleId::HH);
                assert_eq!(report.removed_nodes, vec![a, b]);
                assert_eq!(report.removed_edges.len(), 3);
                let (_, edge) = g.edges().next().unwrap();
                assert_eq!(edge.endpoints, [input, output]);
                assert_eq!(
                    edge.kind,
                    if left == right {
                        EdgeKind::Plain
                    } else {
                        EdgeKind::Hadamard
                    }
                );
            }
        }
    }
}
#[test]
fn fusion_rejects_parallel_connections_self_loops_and_wrong_kinds() {
    for (kind, rule) in [
        (NodeKind::ZSpider, RuleId::ZFusion),
        (NodeKind::XSpider, RuleId::XFusion),
        (NodeKind::Hadamard, RuleId::HH),
    ] {
        for join_kind in [EdgeKind::Hadamard, EdgeKind::Transport] {
            let mut g = Graph::default();
            let p = g.space().standard_site().unwrap();
            let phase = if kind == NodeKind::Hadamard {
                None
            } else {
                Some(phase(1))
            };
            let a = g.add_node(kind, p, phase).unwrap();
            let b = g.add_node(kind, p, phase).unwrap();
            g.add_edge(a, b, join_kind).unwrap();
            if kind == NodeKind::Hadamard {
                let input = boundary(&mut g);
                let output = boundary(&mut g);
                g.add_edge(input, a, EdgeKind::Plain).unwrap();
                g.add_edge(b, output, EdgeKind::Plain).unwrap();
                g.set_boundaries(vec![input], vec![output]).unwrap();
            }
            assert!(find_matches(&g, rule).unwrap().is_empty());
        }
        let mut g = Graph::default();
        let p = g.space().standard_site().unwrap();
        let phase = if kind == NodeKind::Hadamard {
            None
        } else {
            Some(phase(1))
        };
        let a = g.add_node(kind, p, phase).unwrap();
        let b = g.add_node(kind, p, phase).unwrap();
        g.add_edge(a, b, EdgeKind::Plain).unwrap();
        let extra = g.add_edge(a, b, EdgeKind::Plain).unwrap();
        assert!(find_matches(&g, rule).unwrap().is_empty());
        if kind != NodeKind::Hadamard {
            g.remove_edge(extra).unwrap();
            g.add_edge(a, a, EdgeKind::Plain).unwrap();
            assert!(find_matches(&g, rule).unwrap().is_empty());
        }
    }
    let mut g = Graph::default();
    let a = spider(&mut g, NodeKind::ZSpider, phase(1));
    let b = spider(&mut g, NodeKind::XSpider, phase(1));
    g.add_edge(a, b, EdgeKind::Plain).unwrap();
    assert!(find_matches(&g, RuleId::ZFusion).unwrap().is_empty());
    assert!(find_matches(&g, RuleId::XFusion).unwrap().is_empty());
}
#[test]
fn identities_and_hh_reject_unsupported_local_shapes() {
    let (g, _, _, _) = pair(
        NodeKind::ZSpider,
        phase(1),
        phase(2),
        EdgeKind::Plain,
        EdgeKind::Plain,
    );
    assert!(find_matches(&g, RuleId::Identity).unwrap().is_empty());
    let mut g = Graph::default();
    let v = spider(&mut g, NodeKind::ZSpider, RationalPhase::ZERO);
    assert!(find_matches(&g, RuleId::Identity).unwrap().is_empty());
    g.add_edge(v, v, EdgeKind::Hadamard).unwrap();
    assert!(find_matches(&g, RuleId::Identity).unwrap().is_empty());
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let h = g.add_node(NodeKind::Hadamard, p, None).unwrap();
    g.add_edge(h, h, EdgeKind::Plain).unwrap();
    assert!(find_matches(&g, RuleId::HH).unwrap().is_empty());
    let mut g = Graph::default();
    let a = spider(&mut g, NodeKind::ZSpider, RationalPhase::ZERO);
    let b = spider(&mut g, NodeKind::XSpider, phase(1));
    g.add_edge(a, b, EdgeKind::Plain).unwrap();
    g.add_edge(a, b, EdgeKind::Transport).unwrap();
    assert!(find_matches(&g, RuleId::Identity).unwrap().is_empty());
}
#[test]
fn geometry_is_preserved_and_never_forgotten_by_local_fusion() {
    let mut space = EuclideanSpace::new(2);
    let p = space.add_site(Point::new(vec![0., 0.]).unwrap()).unwrap();
    let q = space.add_site(Point::new(vec![0., 0.]).unwrap()).unwrap();
    let mut g = Graph::new(space);
    let a = g.add_node(NodeKind::ZSpider, p, Some(phase(1))).unwrap();
    let b = g.add_node(NodeKind::ZSpider, q, Some(phase(2))).unwrap();
    let transport = g.add_edge(a, b, EdgeKind::Transport).unwrap();
    assert!(find_matches(&g, RuleId::ZFusion).unwrap().is_empty());
    let c = g.add_node(NodeKind::ZSpider, p, Some(phase(3))).unwrap();
    g.add_edge(c, a, EdgeKind::Plain).unwrap();
    let layout = LayoutPoint::new(7., 9.).unwrap();
    g.set_layout(c, Some(layout)).unwrap();
    let before_space = g.space().clone();
    apply_checked(&mut g, RuleId::ZFusion);
    assert_eq!(g.edge(transport).unwrap().endpoints, [c, b]);
    assert_eq!(g.edge(transport).unwrap().kind, EdgeKind::Transport);
    assert_eq!(g.space(), &before_space);
    assert_eq!(g.node(c).unwrap().layout, Some(layout));
}
#[test]
fn stale_matches_are_rejected_without_mutation() {
    let (mut g, a, b, join) = pair(
        NodeKind::ZSpider,
        phase(1),
        phase(2),
        EdgeKind::Plain,
        EdgeKind::Plain,
    );
    let candidate = first(&g, RuleId::ZFusion);
    g.set_layout(a, Some(LayoutPoint::new(1., 2.).unwrap()))
        .unwrap();
    let before = g.clone();
    assert_eq!(
        apply(&mut g, &candidate, Verification::default()),
        Err(Error::StaleRewriteMatch)
    );
    assert_eq!(g, before);
    let candidate = first(&g, RuleId::ZFusion);
    apply(&mut g, &candidate, Verification::default()).unwrap();
    let before = g.clone();
    assert_eq!(
        apply(&mut g, &candidate, Verification::default()),
        Err(Error::StaleRewriteMatch)
    );
    assert_eq!(g, before);
    assert_eq!(g.node(b), Err(Error::UnknownNode));
    assert_eq!(g.edge(join), Err(Error::UnknownEdge));
}
#[test]
fn unsupported_phase_budget_and_overflow_fail_atomically() {
    let (mut g, _, _, _) = pair(
        NodeKind::ZSpider,
        RationalPhase::new(1, 3).unwrap(),
        phase(1),
        EdgeKind::Plain,
        EdgeKind::Plain,
    );
    let candidate = first(&g, RuleId::ZFusion);
    let before = g.clone();
    assert_eq!(
        apply(&mut g, &candidate, Verification::default()),
        Err(Error::UnsupportedPhase)
    );
    assert_eq!(g, before);
    let report = apply(&mut g, &candidate, Verification::NotRequested).unwrap();
    assert_eq!(report.semantics, SemanticVerification::NotRequested);
    let (mut g, _, _, _) = pair(
        NodeKind::ZSpider,
        phase(1),
        phase(2),
        EdgeKind::Plain,
        EdgeKind::Plain,
    );
    let candidate = first(&g, RuleId::ZFusion);
    let before = g.clone();
    assert_eq!(
        apply(
            &mut g,
            &candidate,
            Verification::Exact(EvaluationLimits {
                max_work: 0,
                ..EvaluationLimits::default()
            })
        ),
        Err(Error::EvaluationLimit(Some("max_work")))
    );
    assert_eq!(g, before);
    let a = RationalPhase::new(1, i128::MAX / 2).unwrap();
    let b = RationalPhase::new(1, i128::MAX / 2 - 1).unwrap();
    let (mut g, _, _, _) = pair(NodeKind::ZSpider, a, b, EdgeKind::Plain, EdgeKind::Plain);
    let candidate = first(&g, RuleId::ZFusion);
    let before = g.clone();
    assert_eq!(
        apply(&mut g, &candidate, Verification::NotRequested),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(g, before);
    let mut g = Graph::default();
    let v = spider(&mut g, NodeKind::ZSpider, RationalPhase::ZERO);
    g.add_edge(v, v, EdgeKind::Plain).unwrap();
    g.multiply_scalar(Cyclotomic8::integer(i128::MAX)).unwrap();
    let candidate = first(&g, RuleId::Identity);
    // The closed loop contributes 2 = sqrt(2)^2, which moves to the factor.
    let mut fits = g.clone();
    apply(&mut fits, &candidate, Verification::NotRequested).unwrap();
    assert_eq!(fits.node_count(), 0);
    assert_eq!(fits.scalar(), Cyclotomic8::integer(i128::MAX));
    assert_eq!(fits.factor().sqrt2_power, 2);
    // It cannot be stored when the factor exponent is already at its bound.
    g.multiply_factor(GlobalFactor {
        sqrt2_power: i128::MAX,
        phase: RationalPhase::ZERO,
    })
    .unwrap();
    let before = g.clone();
    assert_eq!(
        apply(&mut g, &candidate, Verification::NotRequested),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(g, before);
}
#[test]
fn simplify_has_deterministic_trace_and_a_real_step_cap() {
    let (g, _, _, _) = pair(
        NodeKind::ZSpider,
        phase(1),
        phase(7),
        EdgeKind::Plain,
        EdgeKind::Plain,
    );
    let mut zero = g.clone();
    let report = simplify(&mut zero, &RuleId::ALL, 0, Verification::default()).unwrap();
    assert_eq!(report.stop, StopReason::StepLimit);
    assert!(report.steps.is_empty());
    assert_eq!(zero, g);
    let mut one = g.clone();
    let report = simplify(&mut one, &RuleId::ALL, 1, Verification::default()).unwrap();
    assert_eq!(report.stop, StopReason::StepLimit);
    assert_eq!(report.steps.len(), 1);
    assert_eq!(report.steps[0].rule, RuleId::ZFusion);
    let mut full = g.clone();
    let report = simplify(&mut full, &RuleId::ALL, 10, Verification::default()).unwrap();
    assert_eq!(report.stop, StopReason::NoMatch);
    assert_eq!(report.steps.len(), 2);
    assert_eq!(report.steps[1].rule, RuleId::Identity);
    assert_eq!(eval(&g), eval(&full));
    let mut repeat = g.clone();
    assert_eq!(
        simplify(&mut repeat, &RuleId::ALL, 10, Verification::default()).unwrap(),
        report
    );
    assert_eq!(repeat, full);
    let mut restricted = g.clone();
    let report = simplify(&mut restricted, &[RuleId::HH], 10, Verification::default()).unwrap();
    assert_eq!(report.stop, StopReason::NoMatch);
    assert_eq!(restricted, g);
    assert_eq!(
        simplify(&mut full, &RuleId::ALL, 0, Verification::default())
            .unwrap()
            .stop,
        StopReason::NoMatch
    );
}
#[test]
fn simplify_rolls_back_earlier_successes_when_a_later_step_fails() {
    let mut g = Graph::default();
    let a = spider(&mut g, NodeKind::ZSpider, phase(1));
    let b = spider(&mut g, NodeKind::ZSpider, phase(2));
    g.add_edge(a, b, EdgeKind::Plain).unwrap();
    let c = spider(
        &mut g,
        NodeKind::ZSpider,
        RationalPhase::new(1, i128::MAX / 2).unwrap(),
    );
    let d = spider(
        &mut g,
        NodeKind::ZSpider,
        RationalPhase::new(1, i128::MAX / 2 - 1).unwrap(),
    );
    g.add_edge(c, d, EdgeKind::Plain).unwrap();
    let mut single = g.clone();
    let report = simplify(
        &mut single,
        &[RuleId::ZFusion],
        1,
        Verification::NotRequested,
    )
    .unwrap();
    assert_eq!(report.steps.len(), 1);
    let before = g.clone();
    assert_eq!(
        simplify(&mut g, &[RuleId::ZFusion], 10, Verification::NotRequested),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(g, before);
}

#[test]
fn branching_fusion_preserves_boundary_permutations_and_existing_parallel_wires() {
    for (kind, rule) in [
        (NodeKind::ZSpider, RuleId::ZFusion),
        (NodeKind::XSpider, RuleId::XFusion),
    ] {
        let mut g = Graph::default();
        let a = spider(&mut g, kind, phase(1));
        let b = spider(&mut g, kind, phase(2));
        let mut ends = vec![];
        for _ in 0..3 {
            ends.push(boundary(&mut g));
        }
        g.add_edge(a, b, EdgeKind::Plain).unwrap();
        g.add_edge(ends[0], a, EdgeKind::Plain).unwrap();
        g.add_edge(b, ends[1], EdgeKind::Hadamard).unwrap();
        g.add_edge(b, ends[2], EdgeKind::Plain).unwrap();
        g.set_boundaries(vec![ends[2]], vec![ends[1], ends[0]])
            .unwrap();
        apply_checked(&mut g, rule);
        assert_eq!(g.inputs(), &[ends[2]]);
        assert_eq!(g.outputs(), &[ends[1], ends[0]]);
    }
    let mut g = Graph::default();
    let a = spider(&mut g, NodeKind::ZSpider, phase(1));
    let b = spider(&mut g, NodeKind::XSpider, phase(2));
    let mid = spider(&mut g, NodeKind::ZSpider, RationalPhase::ZERO);
    let existing = g.add_edge(a, b, EdgeKind::Hadamard).unwrap();
    g.add_edge(a, mid, EdgeKind::Plain).unwrap();
    g.add_edge(mid, b, EdgeKind::Plain).unwrap();
    apply_checked(&mut g, RuleId::Identity);
    assert_eq!(g.edges().count(), 2);
    assert_eq!(g.edge(existing).unwrap().kind, EdgeKind::Hadamard);
}
#[test]
fn spatial_identity_and_hh_do_not_contract_transport_terms() {
    for kind in [NodeKind::ZSpider, NodeKind::Hadamard] {
        let mut space = EuclideanSpace::new(1);
        let p = space.add_site(Point::new(vec![0.]).unwrap()).unwrap();
        let q = space.add_site(Point::new(vec![1.]).unwrap()).unwrap();
        let mut g = Graph::new(space);
        let phase = if kind == NodeKind::ZSpider {
            Some(RationalPhase::ZERO)
        } else {
            None
        };
        let a = g.add_node(kind, p, phase).unwrap();
        let b = g.add_node(kind, p, phase).unwrap();
        let i = g.add_node(NodeKind::Boundary, q, None).unwrap();
        let o = g.add_node(NodeKind::Boundary, p, None).unwrap();
        g.add_edge(i, a, EdgeKind::Transport).unwrap();
        g.add_edge(a, b, EdgeKind::Plain).unwrap();
        g.add_edge(b, o, EdgeKind::Plain).unwrap();
        g.set_boundaries(vec![i], vec![o]).unwrap();
        if kind == NodeKind::Hadamard {
            assert!(find_matches(&g, RuleId::HH).unwrap().is_empty());
        } else {
            let matches = find_matches(&g, RuleId::Identity).unwrap();
            assert_eq!(matches.len(), 1);
            assert_eq!(matches[0].nodes().collect::<Vec<_>>(), vec![b]);
        }
    }
}
/// A wire with `length` two-legged spiders or Hadamard nodes between its boundaries.
fn long_wire(length: usize, pattern: &[(NodeKind, Option<(i128, i128)>)]) -> Graph {
    let mut g = Graph::default();
    let site = g.space().standard_site().unwrap();
    let input = g.add_node(NodeKind::Boundary, site, None).unwrap();
    let mut last = input;
    for k in 0..length {
        let (kind, phase) = pattern[k % pattern.len()];
        let phase = phase.map(|(n, d)| RationalPhase::new(n, d).unwrap());
        let node = g.add_node(kind, site, phase).unwrap();
        g.add_edge(last, node, EdgeKind::Plain).unwrap();
        last = node;
    }
    let output = g.add_node(NodeKind::Boundary, site, None).unwrap();
    g.add_edge(last, output, EdgeKind::Plain).unwrap();
    g.set_boundaries(vec![input], vec![output]).unwrap();
    g
}
#[test]
fn long_wires_are_simplified_by_every_local_rule() {
    let n = 1600;
    // Fusion leaves one spider with phase 1600/4 = 0 modulo two, which is an identity.
    let z = [(NodeKind::ZSpider, Some((1, 4)))];
    let zx = [
        (NodeKind::ZSpider, Some((0, 1))),
        (NodeKind::XSpider, Some((0, 1))),
    ];
    let h = [(NodeKind::Hadamard, None)];
    for (pattern, steps) in [(&z[..], n), (&zx[..], n), (&h[..], n / 2)] {
        let mut g = long_wire(n, pattern);
        let report = simplify(&mut g, &RuleId::ALL, n, Verification::NotRequested).unwrap();
        assert_eq!((g.node_count(), g.edge_count()), (2, 1));
        assert_eq!(
            (report.steps.len(), report.stop),
            (steps, StopReason::NoMatch)
        );
        assert_eq!(g.scalar(), Cyclotomic8::ONE);
    }
}
#[test]
fn matching_work_is_proportional_to_the_length_of_a_wire() {
    let z = [(NodeKind::ZSpider, Some((1, 4)))];
    let h = [(NodeKind::Hadamard, None)];
    for pattern in [z, h] {
        let work = |length| {
            let mut g = long_wire(length, &pattern);
            let report = simplify(&mut g, &RuleId::ALL, length, Verification::NotRequested);
            report.unwrap().work_consumed
        };
        // Equal increments for equal lengths: no term grows faster than linearly.
        let [a, b, c] = [work(200), work(400), work(600)];
        assert_eq!(c - b, b - a);
    }
}
/// `count` wires from site 0 to site 0, each with a spider at site 1.
fn detours(count: usize) -> Graph {
    let mut space = EuclideanSpace::new(1);
    let [origin, away] = [0., 1.].map(|x| space.add_site(Point::new(vec![x]).unwrap()).unwrap());
    let mut g = Graph::new(space);
    let (mut inputs, mut outputs) = (vec![], vec![]);
    for _ in 0..count {
        let middle = g.add_node(NodeKind::ZSpider, away, Some(phase(1))).unwrap();
        for list in [&mut inputs, &mut outputs] {
            let end = g.add_node(NodeKind::Boundary, origin, None).unwrap();
            g.add_edge(middle, end, EdgeKind::Transport).unwrap();
            list.push(end);
        }
    }
    g.set_boundaries(inputs, outputs).unwrap();
    g
}
#[test]
fn relocations_and_their_reports_do_not_grow_with_unrelated_wires() {
    let run = |count| {
        let mut g = detours(count);
        let sites: Vec<_> = g.space().sites().map(|(id, _)| id).collect();
        let [origin, away] = sites[..] else { panic!() };
        let report = simplify(
            &mut g,
            &[RuleId::Relocate],
            count,
            Verification::NotRequested,
        );
        let report = report.unwrap();
        assert_eq!(
            (report.steps.len(), report.stop),
            (count, StopReason::NoMatch)
        );
        for step in &report.steps {
            // Two transports of length one become local; no other term is listed.
            let ends = step.cost.removed.iter().map(|term| term.sites);
            assert_eq!(ends.collect::<Vec<_>>(), [[away, origin]; 2]);
            assert!(step.cost.added.is_empty());
            let CostRelation::IntervalBound {
                before_lower_bits,
                after_upper_bits,
            } = step.cost.relation
            else {
                panic!("a relocation has bounds");
            };
            let [lower, upper] = [before_lower_bits, after_upper_bits].map(f64::from_bits);
            assert!((lower - 2.).abs() < 1e-9 && lower <= 2. && upper == 0.);
        }
        report.work_consumed
    };
    let [a, b, c] = [run(100), run(200), run(300)];
    assert_eq!(c - b, b - a);
    // Slow if any step examines the complete graph.
    run(4000);
}
#[test]
fn a_work_limit_keeps_the_finished_steps() {
    let source = long_wire(6, &[(NodeKind::ZSpider, Some((1, 3)))]);
    let run = |max_work| {
        let mut g = source.clone();
        let limits = RewriteLimits {
            max_steps: 100,
            max_work,
        };
        let report = simplify(&mut g, &RuleId::ALL, limits, Verification::NotRequested).unwrap();
        assert!(report.work_consumed <= max_work);
        (g, report)
    };
    let (_, full) = run(RewriteLimits::default().max_work);
    // Six phases 1/3 add to zero, so five fusions leave an identity spider.
    assert_eq!((full.steps.len(), full.stop), (6, StopReason::NoMatch));
    for max_work in 0..full.work_consumed {
        let (g, report) = run(max_work);
        assert_eq!(report.stop, StopReason::WorkLimit, "{max_work}");
        // The kept steps are a prefix, and the graph is the one after them.
        let done = report.steps.len();
        assert_eq!(report.steps[..], full.steps[..done]);
        assert_eq!(g.node_count(), 8 - done);
        g.validate().unwrap();
    }
    assert_eq!(run(full.work_consumed).1, full);
}
/// Random diagrams on three sites of a line, with every kind of node, squares for the
/// bialgebra rule, parallel edges, and self-loops.
fn random_diagram(seed: u64) -> Graph {
    let mut random = Random(seed);
    let mut space = EuclideanSpace::new(1);
    let sites = [0., 1., 5.].map(|x| space.add_site(Point::new(vec![x]).unwrap()).unwrap());
    let mut g = Graph::new(space);
    let mut spiders = vec![];
    let near = if seed.is_multiple_of(2) { 1 } else { 3 };
    for _ in 0..3 + random.below(5) {
        let kind = [NodeKind::ZSpider, NodeKind::XSpider][random.below(2)];
        let phase = RationalPhase::new([0, 0, 0, 1, 4][random.below(5)], 4).unwrap();
        let site = sites[random.below(near)];
        spiders.push(g.add_node(kind, site, Some(phase)).unwrap());
    }
    if random.below(2) == 0 {
        let site = sites[random.below(near)];
        let mut corner = |kind| g.add_node(kind, site, Some(RationalPhase::ZERO)).unwrap();
        let z = [corner(NodeKind::ZSpider), corner(NodeKind::ZSpider)];
        let x = [corner(NodeKind::XSpider), corner(NodeKind::XSpider)];
        for a in z {
            for b in x {
                g.add_edge(a, b, EdgeKind::Plain).unwrap();
            }
        }
        for node in z.into_iter().chain(x) {
            let far = spiders[random.below(spiders.len())];
            connect(&mut g, node, far, &sites, &mut random);
        }
    }
    for _ in 0..3 + random.below(8) {
        let [a, b] = [0; 2].map(|_| spiders[random.below(spiders.len())]);
        connect(&mut g, a, b, &sites, &mut random);
    }
    g
}
/// Connect two nodes directly or through identity and Hadamard nodes at random sites.
fn connect(g: &mut Graph, a: NodeId, b: NodeId, sites: &[SiteId], random: &mut Random) {
    let mut last = a;
    for step in (0..random.below(4)).rev() {
        let kind = [NodeKind::Identity, NodeKind::Identity, NodeKind::Hadamard][random.below(3)];
        let site = if random.below(2) == 0 {
            g.node(last).unwrap().site
        } else {
            sites[(random.below(3) + step) % 3]
        };
        let node = g.add_node(kind, site, None).unwrap();
        link(g, last, node, random);
        last = node;
    }
    link(g, last, b, random);
}
fn link(g: &mut Graph, a: NodeId, b: NodeId, random: &mut Random) {
    let local = g.node(a).unwrap().site == g.node(b).unwrap().site;
    let kind = match random.below(8) {
        0 => EdgeKind::Transport,
        1 if local => EdgeKind::Hadamard,
        _ if local => EdgeKind::Plain,
        _ => EdgeKind::Transport,
    };
    g.add_edge(a, b, kind).unwrap();
}
#[test]
fn local_updates_find_the_same_steps_as_a_complete_search() {
    // The definition: the first match of the first rule that has one, found again after
    // every step by the public search, and applied by the audited public rewrite.
    let complete = |g: &mut Graph, rules: &[RuleId], max: usize| {
        let mut steps = vec![];
        while steps.len() < max {
            let mut found = rules.iter().map(|&rule| find_matches(g, rule).unwrap());
            let Some(found) = found.find_map(|list| list.into_iter().next()) else {
                return (steps, StopReason::NoMatch);
            };
            steps.push(apply(g, &found, Verification::NotRequested).unwrap());
        }
        (steps, StopReason::StepLimit)
    };
    let reversed: Vec<_> = RuleId::ALL.into_iter().rev().collect();
    let late = [
        RuleId::Bialgebra,
        RuleId::Hopf,
        RuleId::HH,
        RuleId::TransportIdentity,
        RuleId::Identity,
        RuleId::Relocate,
        RuleId::TransportDirect,
        RuleId::XFusion,
    ];
    let mut used = vec![0; RuleId::ALL.len()];
    for seed in 0..200 {
        let source = random_diagram(seed);
        source.validate().unwrap();
        for rules in [&RuleId::ALL[..], &reversed, &late] {
            let (mut expected, mut actual) = (source.clone(), source.clone());
            let (steps, stop) = complete(&mut expected, rules, 40);
            let report = simplify(&mut actual, rules, 40, Verification::NotRequested).unwrap();
            for step in &steps {
                used[step.rule as usize] += 1;
            }
            assert_eq!(report.steps, steps, "seed {seed}");
            assert_eq!(actual, expected, "seed {seed}");
            // The definition reports a limit without looking for another match.
            assert!(report.stop == stop || steps.len() == 40);
        }
    }
    // Every rule took part.
    assert!(used.iter().all(|&n| n > 5), "{used:?}");
}
#[test]
fn a_completed_square_is_found_at_its_opposite_edge() {
    // The smallest edge joins z[0] and x[0]. An identity node on the edge from z[1] to x[1]
    // hides the square; its removal changes neither z[0], x[0], nor their edges.
    let mut g = Graph::default();
    let site = g.space().standard_site().unwrap();
    let z = [0; 2].map(|j| spider(&mut g, NodeKind::ZSpider, phase(j)));
    let x = [0; 2].map(|j| spider(&mut g, NodeKind::XSpider, phase(j)));
    for (a, b) in [(z[0], x[0]), (z[0], x[1]), (z[1], x[0])] {
        g.add_edge(a, b, EdgeKind::Plain).unwrap();
    }
    let middle = g.add_node(NodeKind::Identity, site, None).unwrap();
    g.add_edge(z[1], middle, EdgeKind::Plain).unwrap();
    g.add_edge(middle, x[1], EdgeKind::Plain).unwrap();
    let ends = [z[0], z[1], x[0], x[1]].map(|node| {
        let end = boundary(&mut g);
        g.add_edge(node, end, EdgeKind::Plain).unwrap();
        end
    });
    g.set_boundaries(ends[..2].to_vec(), ends[2..].to_vec())
        .unwrap();
    let rules = [RuleId::Bialgebra, RuleId::Identity];
    let report = simplify(&mut g, &rules, 10, Verification::default()).unwrap();
    let used: Vec<_> = report.steps.iter().map(|step| step.rule).collect();
    assert_eq!(used, [RuleId::Identity, RuleId::Bialgebra]);
}
#[test]
fn a_huge_cost_elsewhere_does_not_hide_a_relocation() {
    // Binary64 numbers near 1e17 are 16 apart, so bounds of the complete cost cannot show a
    // saving of 2. The changed terms alone can.
    let mut space = EuclideanSpace::new(1);
    let [origin, near, far] =
        [0., 1., 1e17].map(|x| space.add_site(Point::new(vec![x]).unwrap()).unwrap());
    let mut g = Graph::new(space);
    let small = g.add_node(NodeKind::ZSpider, near, Some(phase(1))).unwrap();
    let large = g.add_node(NodeKind::Identity, far, None).unwrap();
    let (mut inputs, mut outputs) = (vec![], vec![]);
    for node in [small, large] {
        for list in [&mut inputs, &mut outputs] {
            let end = g.add_node(NodeKind::Boundary, origin, None).unwrap();
            g.add_edge(node, end, EdgeKind::Transport).unwrap();
            list.push(end);
        }
    }
    g.set_boundaries(inputs, outputs).unwrap();
    let report = simplify(&mut g, &[RuleId::Relocate], 10, Verification::default()).unwrap();
    let at = |id| g.node(id).unwrap().site;
    assert_eq!([at(small), at(large)], [origin; 2]);
    let moved: Vec<_> = report
        .steps
        .iter()
        .map(|step| &step.involved_nodes)
        .collect();
    assert!(moved[0].contains(&small) && moved[1].contains(&large));
}
