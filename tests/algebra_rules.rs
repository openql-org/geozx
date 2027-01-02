// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::rewrite::*;
use geozx::*;
#[path = "common/circuits.rs"]
mod circuits;
fn spider(g: &mut Graph, kind: NodeKind) -> NodeId {
    g.add_node(
        kind,
        g.space().standard_site().unwrap(),
        Some(RationalPhase::ZERO),
    )
    .unwrap()
}
fn pattern(bialgebra: bool) -> Graph {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let mut zs = vec![];
    let mut xs = vec![];
    for _ in 0..if bialgebra { 2 } else { 1 } {
        zs.push(spider(&mut g, NodeKind::ZSpider));
        xs.push(spider(&mut g, NodeKind::XSpider));
    }
    if bialgebra {
        for &z in &zs {
            for &x in &xs {
                g.add_edge(z, x, EdgeKind::Plain).unwrap();
            }
        }
    } else {
        for _ in 0..2 {
            g.add_edge(zs[0], xs[0], EdgeKind::Plain).unwrap();
        }
    }
    let mut inputs = vec![];
    let mut outputs = vec![];
    for &z in &zs {
        let b = g.add_node(NodeKind::Boundary, p, None).unwrap();
        g.add_edge(b, z, EdgeKind::Plain).unwrap();
        inputs.push(b);
    }
    for &x in &xs {
        let b = g.add_node(NodeKind::Boundary, p, None).unwrap();
        g.add_edge(x, b, EdgeKind::Plain).unwrap();
        outputs.push(b);
    }
    g.set_boundaries(inputs, outputs).unwrap();
    g
}
#[test]
fn hopf_retains_the_required_half_scalar() {
    let mut g = pattern(false);
    let before = evaluate(&g, EvaluationLimits::default()).unwrap();
    let reference = evaluate_reference(&g, EvaluationLimits::default()).unwrap();
    assert_eq!(before, reference);
    let candidates = find_matches(&g, RuleId::Hopf).unwrap();
    assert_eq!(candidates.len(), 1);
    let report = apply(&mut g, &candidates[0], Verification::default()).unwrap();
    assert_eq!(report.rule.as_str(), "ZX_HOPF");
    assert_eq!(report.scalar_after, Cyclotomic8::new([1, 0, 0, 0], 1));
    assert_eq!(report.removed_edges.len(), 2);
    assert!(report.removed_nodes.is_empty());
    assert!(report.cost.removed.is_empty() && report.cost.added.is_empty());
    assert_eq!(evaluate(&g, EvaluationLimits::default()).unwrap(), before);
    assert_eq!(
        evaluate_reference(&g, EvaluationLimits::default()).unwrap(),
        before
    );
}
#[test]
fn bialgebra_reduces_the_complete_bipartite_pattern_with_inverse_sqrt_two() {
    let mut g = pattern(true);
    let ends = (g.inputs().to_vec(), g.outputs().to_vec());
    let limits = EvaluationLimits {
        max_work: 100_000_000,
        ..EvaluationLimits::default()
    };
    let before = evaluate(&g, limits).unwrap();
    assert_eq!(before, evaluate_reference(&g, limits).unwrap());
    let candidates = find_matches(&g, RuleId::Bialgebra).unwrap();
    assert_eq!(candidates.len(), 1);
    let report = apply(&mut g, &candidates[0], Verification::default()).unwrap();
    assert_eq!(report.rule.as_str(), "ZX_BIALGEBRA");
    assert_eq!(report.removed_nodes.len(), 2);
    assert_eq!(report.removed_edges.len(), 4);
    assert_eq!(report.added_edges.len(), 1);
    assert_eq!(report.scalar_after, Cyclotomic8::inv_sqrt_two());
    assert_eq!((g.inputs(), g.outputs()), (&ends.0[..], &ends.1[..]));
    assert_eq!(evaluate(&g, limits).unwrap(), before);
    assert_eq!(evaluate_reference(&g, limits).unwrap(), before);
}
#[test]
fn two_cnots_reduce_to_identity_without_dropping_global_scalar() {
    let cx = circuits::gate(2, circuits::Gate::Cx(0, 1));
    let mut g = cx.compose(&cx).unwrap();
    let expected = evaluate(&circuits::identity(2), EvaluationLimits::default()).unwrap();
    assert_eq!(evaluate(&g, EvaluationLimits::default()).unwrap(), expected);
    let report = simplify(&mut g, &RuleId::ALL, 128, Verification::default()).unwrap();
    assert_eq!(report.stop, StopReason::NoMatch);
    assert!(report.steps.iter().any(|r| r.rule == RuleId::Hopf));
    assert_eq!(g.nodes().count(), 4);
    assert_eq!(g.edges().count(), 2);
    assert_eq!(g.scalar(), Cyclotomic8::ONE);
    assert_eq!(evaluate(&g, EvaluationLimits::default()).unwrap(), expected);
}
#[test]
fn toffoli_is_exactly_the_controlled_controlled_not_permutation() {
    let g = circuits::toffoli();
    let limits = EvaluationLimits::default();
    // The reference sums over two bits for each edge, more terms than a 64-bit number counts.
    assert!(2 * g.edges().count() >= 64);
    assert_eq!(
        evaluate_reference(&g, limits),
        Err(Error::EvaluationLimit(None))
    );
    let matrix = evaluate(&g, limits).unwrap();
    for column in 0..8 {
        for row in 0..8 {
            let output = if column & 6 == 6 { column ^ 1 } else { column };
            assert_eq!(
                matrix.get(row, column),
                Some(if row == output {
                    Cyclotomic8::ONE
                } else {
                    Cyclotomic8::ZERO
                })
            );
        }
    }
}
#[test]
fn sparse_id_rewrites_and_boundary_permutations_match_the_reference() {
    let mut g = pattern(false);
    let p = g.space().standard_site().unwrap();
    let unused = spider(&mut g, NodeKind::ZSpider);
    g.remove_node(unused).unwrap();
    let extra = g
        .add_edge(g.inputs()[0], g.outputs()[0], EdgeKind::Plain)
        .unwrap();
    g.remove_edge(extra).unwrap();
    let h = g.add_node(NodeKind::Hadamard, p, None).unwrap();
    g.add_edge(h, h, EdgeKind::Plain).unwrap();
    assert_eq!(
        evaluate(&g, EvaluationLimits::default()).unwrap(),
        evaluate_reference(&g, EvaluationLimits::default()).unwrap()
    );
}

#[test]
fn closed_hopf_component_preserves_its_scalar_exactly() {
    let mut g = pattern(false);
    let i = g.inputs()[0];
    let o = g.outputs()[0];
    g.remove_node(i).unwrap();
    g.remove_node(o).unwrap();
    let before = evaluate(&g, EvaluationLimits::default()).unwrap();
    assert_eq!(before.data(), &[Cyclotomic8::integer(2)]);
    let candidate = find_matches(&g, RuleId::Hopf).unwrap().remove(0);
    apply(&mut g, &candidate, Verification::default()).unwrap();
    assert_eq!(evaluate(&g, EvaluationLimits::default()).unwrap(), before);
}
#[test]
fn algebra_rules_reject_hadamard_connections_extra_edges_and_target_loops() {
    for rule in [RuleId::Hopf, RuleId::Bialgebra] {
        let mut g = pattern(rule == RuleId::Bialgebra);
        let edge = g.edges().next().unwrap().0;
        let endpoints = g.edge(edge).unwrap().endpoints;
        g.remove_edge(edge).unwrap();
        g.add_edge(endpoints[0], endpoints[1], EdgeKind::Hadamard)
            .unwrap();
        assert!(find_matches(&g, rule).unwrap().is_empty());
        let mut g = pattern(rule == RuleId::Bialgebra);
        let endpoint = g.edges().next().unwrap().1.endpoints[0];
        g.add_edge(endpoint, endpoint, EdgeKind::Plain).unwrap();
        assert!(find_matches(&g, rule).unwrap().is_empty());
    }
    let mut g = pattern(false);
    let endpoints = g.edges().next().unwrap().1.endpoints;
    g.add_edge(endpoints[0], endpoints[1], EdgeKind::Plain)
        .unwrap();
    assert!(find_matches(&g, RuleId::Hopf).unwrap().is_empty());
}

#[test]
fn bialgebra_is_independent_of_internal_edge_orientation() {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let zs = [
        spider(&mut g, NodeKind::ZSpider),
        spider(&mut g, NodeKind::ZSpider),
    ];
    let xs = [
        spider(&mut g, NodeKind::XSpider),
        spider(&mut g, NodeKind::XSpider),
    ];
    for x in xs {
        for z in zs {
            g.add_edge(x, z, EdgeKind::Plain).unwrap();
        }
    }
    let mut inputs = vec![];
    let mut outputs = vec![];
    for z in zs {
        let b = g.add_node(NodeKind::Boundary, p, None).unwrap();
        g.add_edge(b, z, EdgeKind::Plain).unwrap();
        inputs.push(b);
    }
    for x in xs {
        let b = g.add_node(NodeKind::Boundary, p, None).unwrap();
        g.add_edge(x, b, EdgeKind::Plain).unwrap();
        outputs.push(b);
    }
    g.set_boundaries(inputs, outputs).unwrap();
    let before = evaluate(&g, EvaluationLimits::default()).unwrap();
    let candidate = find_matches(&g, RuleId::Bialgebra).unwrap().remove(0);
    apply(&mut g, &candidate, Verification::default()).unwrap();
    assert_eq!(evaluate(&g, EvaluationLimits::default()).unwrap(), before);
    let mut wrong = Graph::default();
    let z = spider(&mut wrong, NodeKind::ZSpider);
    let a = spider(&mut wrong, NodeKind::XSpider);
    let b = spider(&mut wrong, NodeKind::XSpider);
    let c = spider(&mut wrong, NodeKind::XSpider);
    for [u, v] in [[z, a], [z, b], [a, c], [b, c]] {
        wrong.add_edge(u, v, EdgeKind::Plain).unwrap();
    }
    assert!(find_matches(&wrong, RuleId::Bialgebra).unwrap().is_empty());
}
