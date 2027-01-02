// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

use super::*;

fn node(graph: &mut Graph, kind: NodeKind) -> NodeId {
    let site = graph.space().standard_site().unwrap();
    graph
        .add_node(
            kind,
            site,
            if matches!(kind, NodeKind::ZSpider | NodeKind::XSpider) {
                Some(RationalPhase::ZERO)
            } else {
                None
            },
        )
        .unwrap()
}
fn closed_fusion() -> (Graph, RewriteMatch) {
    let mut graph = Graph::default();
    let a = node(&mut graph, NodeKind::ZSpider);
    let b = node(&mut graph, NodeKind::ZSpider);
    graph.add_edge(a, b, EdgeKind::Plain).unwrap();
    let candidate = find_matches(&graph, RuleId::ZFusion).unwrap().remove(0);
    (graph, candidate)
}
#[test]
fn snapshot_check_distinguishes_stale_candidates_and_real_failures() {
    let (_, candidate) = closed_fusion();
    assert_eq!(
        check_snapshot(&candidate, Ok(Some(candidate.clone()))),
        Ok(())
    );
    assert_eq!(
        check_snapshot(&candidate, Ok(None)),
        Err(Error::StaleRewriteMatch)
    );
    for error in [Error::UnknownNode, Error::UnknownEdge] {
        assert_eq!(
            check_snapshot(&candidate, Err(error)),
            Err(Error::StaleRewriteMatch)
        );
    }
    assert_eq!(
        check_snapshot(&candidate, Err(Error::ArithmeticOverflow)),
        Err(Error::ArithmeticOverflow)
    );
}
#[test]
fn malformed_targets_and_incomplete_hh_are_not_candidates() {
    let (mut graph, mut candidate) = closed_fusion();
    let a = candidate.nodes[0].0;
    assert_eq!(match_target(&graph, RuleId::HH, Target::Node(a)), Ok(None));
    candidate.rule = RuleId::Identity;
    assert_eq!(
        match_target(&graph, candidate.rule, candidate.target),
        Ok(None)
    );
    let before = graph.clone();
    assert_eq!(
        mutate(&mut graph, &candidate),
        Err(Error::RewriteInvariantViolation)
    );
    assert_eq!(graph, before);
    let mut graph = Graph::default();
    let a = node(&mut graph, NodeKind::Hadamard);
    let b = node(&mut graph, NodeKind::Hadamard);
    let edge = graph.add_edge(a, b, EdgeKind::Plain).unwrap();
    assert_eq!(
        match_target(&graph, RuleId::HH, Target::Edge(edge)),
        Ok(None)
    );
    assert_eq!(
        outside(&graph, a, Some(edge)),
        Err(Error::RewriteInvariantViolation)
    );
}
#[test]
fn local_edge_composition_rejects_transport_in_either_position() {
    assert_eq!(
        join_kind(EdgeKind::Transport, EdgeKind::Plain),
        Err(Error::RewriteInvariantViolation)
    );
    assert_eq!(
        join_kind(EdgeKind::Plain, EdgeKind::Transport),
        Err(Error::RewriteInvariantViolation)
    );
}
#[test]
fn commit_gate_rejects_semantic_change_without_changing_the_source() {
    let graph = Graph::default();
    let boundary = boundaries(&graph).unwrap();
    let cost = transport_terms(&graph).unwrap();
    let matrix = evaluate(&graph, EvaluationLimits::default()).unwrap();
    let mut changed = graph.clone();
    changed.multiply_scalar(Cyclotomic8::integer(2)).unwrap();
    assert!(matches!(
        audit_change(
            CostRelation::UnchangedTerms,
            &changed,
            &boundary,
            &cost,
            Some(&matrix),
            Verification::default()
        ),
        Err(Error::SemanticMismatch)
    ));
    assert_eq!(graph.scalar(), Cyclotomic8::ONE);
    assert!(matches!(
        audit_change(
            CostRelation::UnchangedTerms,
            &graph,
            &boundary,
            &cost,
            Some(&matrix),
            Verification::Exact(EvaluationLimits {
                max_work: 0,
                ..EvaluationLimits::default()
            })
        ),
        Err(Error::EvaluationLimit(Some("max_work")))
    ));
    assert_eq!(
        audit_change(
            CostRelation::UnchangedTerms,
            &graph,
            &boundary,
            &cost,
            Some(&matrix),
            Verification::default()
        )
        .unwrap()
        .semantics,
        SemanticVerification::Exact
    );
}
#[test]
fn commit_gate_rejects_boundary_and_transport_changes_even_if_unverified() {
    let graph = Graph::default();
    let boundary = boundaries(&graph).unwrap();
    let cost = transport_terms(&graph).unwrap();
    let mut changed = graph.clone();
    let a = node(&mut changed, NodeKind::Boundary);
    let b = node(&mut changed, NodeKind::Boundary);
    changed.add_edge(a, b, EdgeKind::Plain).unwrap();
    changed.set_boundaries(vec![a], vec![b]).unwrap();
    assert!(matches!(
        audit_change(
            CostRelation::UnchangedTerms,
            &changed,
            &boundary,
            &cost,
            None,
            Verification::NotRequested
        ),
        Err(Error::RewriteInvariantViolation)
    ));
    let mut changed = graph.clone();
    let a = node(&mut changed, NodeKind::ZSpider);
    let b = node(&mut changed, NodeKind::XSpider);
    changed.add_edge(a, b, EdgeKind::Transport).unwrap();
    assert!(matches!(
        audit_change(
            CostRelation::UnchangedTerms,
            &changed,
            &boundary,
            &cost,
            None,
            Verification::NotRequested
        ),
        Err(Error::RewriteInvariantViolation)
    ));
    let mut changed = graph.clone();
    node(&mut changed, NodeKind::Identity);
    assert!(matches!(
        audit_change(
            CostRelation::UnchangedTerms,
            &changed,
            &boundary,
            &cost,
            None,
            Verification::NotRequested
        ),
        Err(Error::InvalidArity {
            expected: 2,
            actual: 0
        })
    ));
}

#[test]
fn faulty_rules_cannot_commit_semantic_boundary_or_transport_changes() {
    fn change_scalar(graph: &mut Graph, _: &RewriteMatch) -> Result<()> {
        graph.multiply_scalar(Cyclotomic8::integer(3))
    }
    fn change_boundary(graph: &mut Graph, _: &RewriteMatch) -> Result<()> {
        let a = node(graph, NodeKind::Boundary);
        let b = node(graph, NodeKind::Boundary);
        graph.add_edge(a, b, EdgeKind::Plain)?;
        graph.set_boundaries(vec![a], vec![b])
    }
    fn change_transport(graph: &mut Graph, _: &RewriteMatch) -> Result<()> {
        let a = node(graph, NodeKind::ZSpider);
        graph.add_edge(a, a, EdgeKind::Transport)?;
        Ok(())
    }
    for (change, error) in [
        (
            change_scalar as fn(&mut Graph, &RewriteMatch) -> Result<()>,
            Error::SemanticMismatch,
        ),
        (change_boundary, Error::RewriteInvariantViolation),
        (change_transport, Error::RewriteInvariantViolation),
    ] {
        let (mut graph, candidate) = closed_fusion();
        let before = graph.clone();
        assert_eq!(
            apply_change(&mut graph, &candidate, Verification::default(), change),
            Err(error)
        );
        assert_eq!(graph, before);
    }
}

#[test]
fn all_rule_commit_paths_work_with_internal_audits() {
    for (kind, rule) in [
        (NodeKind::ZSpider, RuleId::ZFusion),
        (NodeKind::XSpider, RuleId::XFusion),
        (NodeKind::Hadamard, RuleId::HH),
    ] {
        let mut graph = Graph::default();
        let a = node(&mut graph, kind);
        let b = node(&mut graph, kind);
        graph.add_edge(a, b, EdgeKind::Plain).unwrap();
        let i = node(&mut graph, NodeKind::Boundary);
        let o = node(&mut graph, NodeKind::Boundary);
        graph.add_edge(i, a, EdgeKind::Plain).unwrap();
        graph.add_edge(b, o, EdgeKind::Hadamard).unwrap();
        graph.set_boundaries(vec![i], vec![o]).unwrap();
        let before = evaluate(&graph, EvaluationLimits::default()).unwrap();
        let report = simplify(
            &mut graph,
            &[rule, RuleId::Identity],
            5,
            Verification::default(),
        )
        .unwrap();
        assert_eq!(report.stop, StopReason::NoMatch);
        assert_eq!(
            before,
            evaluate(&graph, EvaluationLimits::default()).unwrap()
        );
    }
    let mut graph = Graph::default();
    let a = node(&mut graph, NodeKind::Identity);
    graph.add_edge(a, a, EdgeKind::Plain).unwrap();
    let candidate = find_matches(&graph, RuleId::Identity).unwrap().remove(0);
    apply(&mut graph, &candidate, Verification::NotRequested).unwrap();
    assert_eq!(graph.scalar(), Cyclotomic8::integer(2));
}

#[test]
fn matching_rejects_every_unsupported_incidence_shape() {
    // An identity touching transport must be left for a geometric rule.
    let mut graph = Graph::default();
    let a = node(&mut graph, NodeKind::Identity);
    let b = node(&mut graph, NodeKind::ZSpider);
    graph.add_edge(a, b, EdgeKind::Plain).unwrap();
    graph.add_edge(a, b, EdgeKind::Transport).unwrap();
    assert_eq!(
        match_target(&graph, RuleId::Identity, Target::Node(a)),
        Ok(None)
    );
    // Trace(H) cannot be treated as the ordinary closed identity scalar.
    let mut graph = Graph::default();
    let a = node(&mut graph, NodeKind::Identity);
    graph.add_edge(a, a, EdgeKind::Hadamard).unwrap();
    assert_eq!(
        match_target(&graph, RuleId::Identity, Target::Node(a)),
        Ok(None)
    );
    // Fusion explicitly excludes existing loops and multiple connecting edges.
    let (mut graph, candidate) = closed_fusion();
    let a = candidate.nodes[0].0;
    let b = candidate.nodes[1].0;
    let loop_edge = graph.add_edge(a, a, EdgeKind::Plain).unwrap();
    assert_eq!(
        match_target(&graph, RuleId::ZFusion, candidate.target),
        Ok(None)
    );
    graph.remove_edge(loop_edge).unwrap();
    graph.add_edge(a, b, EdgeKind::Plain).unwrap();
    assert_eq!(
        match_target(&graph, RuleId::ZFusion, candidate.target),
        Ok(None)
    );
    // HH cannot swallow a transport endpoint.
    let mut graph = Graph::default();
    let a = node(&mut graph, NodeKind::Hadamard);
    let b = node(&mut graph, NodeKind::Hadamard);
    let edge = graph.add_edge(a, b, EdgeKind::Plain).unwrap();
    let x = node(&mut graph, NodeKind::ZSpider);
    graph.add_edge(x, a, EdgeKind::Transport).unwrap();
    graph.add_edge(b, x, EdgeKind::Plain).unwrap();
    assert_eq!(
        match_target(&graph, RuleId::HH, Target::Edge(edge)),
        Ok(None)
    );
    assert_eq!(
        join_kind(EdgeKind::Plain, EdgeKind::Plain),
        Ok(EdgeKind::Plain)
    );
    assert_eq!(
        join_kind(EdgeKind::Hadamard, EdgeKind::Hadamard),
        Ok(EdgeKind::Plain)
    );
}

#[test]
fn triangle_certificate_rejects_unrelated_or_forged_cost_changes() {
    let mut graph = Graph::default();
    let a = node(&mut graph, NodeKind::ZSpider);
    let e0 = graph.add_edge(a, a, EdgeKind::Transport).unwrap();
    let e1 = graph.add_edge(a, a, EdgeKind::Transport).unwrap();
    let e2 = graph.add_edge(a, a, EdgeKind::Transport).unwrap();
    let start = SiteId(0);
    let via = SiteId(1);
    let end = SiteId(2);
    let term = |edge, sites| TransportTerm { edge, sites };
    let before = [term(e0, [start, via]), term(e1, [via, end])];
    let after = [term(e2, [start, end])];
    let relation = CostRelation::TriangleInequality { via };
    assert!(cost_compatible(&relation, &before, &after));
    assert!(cost_compatible(
        &relation,
        &[term(e0, [via, start]), term(e1, [end, via])],
        &[term(e2, [end, start])]
    ));
    assert!(!cost_compatible(&relation, &before[..1], &after));
    assert!(!cost_compatible(&relation, &before, &[]));
    assert!(!cost_compatible(
        &relation,
        &[term(e0, [start, end]), before[1].clone()],
        &after
    ));
    assert!(!cost_compatible(
        &relation,
        &before,
        &[term(e2, [via, end])]
    ));
    assert!(!cost_compatible(
        &CostRelation::ZeroLengthRemoval,
        &before,
        &after
    ));
    assert!(!cost_compatible(
        &CostRelation::ZeroLengthRemoval,
        &before[..1],
        &[]
    ));
    assert!(cost_compatible(
        &CostRelation::ZeroLengthRemoval,
        &[term(e0, [start, start])],
        &[]
    ));
    // The changes of the complete lists: unchanged terms are left out, moved ends are not.
    let same = term_changes(&before, &before);
    assert_eq!(same, (vec![], vec![]));
    assert!(cost_compatible(
        &CostRelation::UnchangedTerms,
        &same.0,
        &same.1
    ));
    let moved = [before[0].clone(), term(e1, [via, start])];
    let changes = term_changes(&before, &moved);
    assert_eq!(changes, (before[1..].to_vec(), moved[1..].to_vec()));
    for (removed, added) in [(&changes.0[..], &[][..]), (&[], &changes.1)] {
        assert!(!cost_compatible(
            &CostRelation::UnchangedTerms,
            removed,
            added
        ));
    }
}

#[test]
fn geometric_rules_execute_through_the_same_transaction_and_audit() {
    assert_eq!(RuleId::TransportIdentity.as_str(), "GEO_TRANSPORT_ID");
    let mut space = crate::EuclideanSpace::new(1);
    let p = space
        .add_site(crate::Point::new(vec![0.]).unwrap())
        .unwrap();
    let q = space
        .add_site(crate::Point::new(vec![1.]).unwrap())
        .unwrap();
    let r = space
        .add_site(crate::Point::new(vec![2.]).unwrap())
        .unwrap();
    let mut graph = Graph::new(space);
    let a = graph.add_node(NodeKind::Boundary, p, None).unwrap();
    let b = graph.add_node(NodeKind::Identity, q, None).unwrap();
    let c = graph.add_node(NodeKind::Boundary, r, None).unwrap();
    graph.add_edge(a, b, EdgeKind::Transport).unwrap();
    graph.add_edge(b, c, EdgeKind::Transport).unwrap();
    graph.set_boundaries(vec![a], vec![c]).unwrap();
    let candidate = find_matches(&graph, RuleId::TransportDirect)
        .unwrap()
        .remove(0);
    let before = evaluate(&graph, EvaluationLimits::default()).unwrap();
    let report = apply(&mut graph, &candidate, Verification::default()).unwrap();
    assert_eq!(
        report.cost.relation,
        CostRelation::TriangleInequality { via: q }
    );
    assert_eq!(
        evaluate(&graph, EvaluationLimits::default()).unwrap(),
        before
    );
    let mut graph = Graph::default();
    let a = node(&mut graph, NodeKind::Identity);
    graph.add_edge(a, a, EdgeKind::Transport).unwrap();
    let candidate = find_matches(&graph, RuleId::TransportIdentity)
        .unwrap()
        .remove(0);
    let report = apply(&mut graph, &candidate, Verification::default()).unwrap();
    assert_eq!(report.cost.relation, CostRelation::ZeroLengthRemoval);
    assert_eq!(graph.edges().next().unwrap().1.kind, EdgeKind::Plain);
}

#[test]
fn geometric_matching_rejects_plain_edges_intervention_and_closed_transport_loop() {
    let (mut graph, candidate) = closed_fusion();
    assert_eq!(
        match_target(&graph, RuleId::TransportIdentity, candidate.target),
        Ok(None)
    );
    let a = candidate.nodes[0].0;
    assert_eq!(
        match_target(&graph, RuleId::TransportDirect, Target::Node(a)),
        Ok(None)
    );
    let identity = node(&mut graph, NodeKind::Identity);
    let edge = graph
        .add_edge(identity, identity, EdgeKind::Transport)
        .unwrap();
    assert_eq!(
        match_target(&graph, RuleId::TransportDirect, Target::Node(identity)),
        Ok(None)
    );
    graph.remove_edge(edge).unwrap();
    graph.add_edge(a, identity, EdgeKind::Plain).unwrap();
    graph.add_edge(identity, a, EdgeKind::Transport).unwrap();
    assert_eq!(
        match_target(&graph, RuleId::TransportDirect, Target::Node(identity)),
        Ok(None)
    );
}

#[test]
fn algebra_rewrites_have_exact_scalar_audits_in_either_edge_orientation() {
    for bialgebra in [false, true] {
        let mut graph = Graph::default();
        let mut zs = vec![];
        let mut xs = vec![];
        for _ in 0..if bialgebra { 2 } else { 1 } {
            zs.push(node(&mut graph, NodeKind::ZSpider));
            xs.push(node(&mut graph, NodeKind::XSpider));
        }
        if bialgebra {
            for &x in &xs {
                for &z in &zs {
                    graph.add_edge(x, z, EdgeKind::Plain).unwrap();
                }
            }
        } else {
            for _ in 0..2 {
                graph.add_edge(xs[0], zs[0], EdgeKind::Plain).unwrap();
            }
        }
        let mut inputs = vec![];
        let mut outputs = vec![];
        for &z in &zs {
            let i = node(&mut graph, NodeKind::Boundary);
            graph.add_edge(i, z, EdgeKind::Plain).unwrap();
            inputs.push(i);
        }
        for &x in &xs {
            let o = node(&mut graph, NodeKind::Boundary);
            graph.add_edge(x, o, EdgeKind::Plain).unwrap();
            outputs.push(o);
        }
        graph.set_boundaries(inputs, outputs).unwrap();
        let rule = if bialgebra {
            RuleId::Bialgebra
        } else {
            RuleId::Hopf
        };
        let candidate = find_matches(&graph, rule).unwrap().remove(0);
        let before = evaluate(&graph, EvaluationLimits::default()).unwrap();
        let result = apply(&mut graph, &candidate, Verification::default()).unwrap();
        assert_eq!(result.semantics, SemanticVerification::Exact);
        assert_eq!(
            evaluate(&graph, EvaluationLimits::default()).unwrap(),
            before
        );
    }
}
#[test]
fn malformed_bialgebra_candidate_with_no_outer_legs_is_rejected() {
    let mut graph = Graph::default();
    let zs = [
        node(&mut graph, NodeKind::ZSpider),
        node(&mut graph, NodeKind::ZSpider),
    ];
    let xs = [
        node(&mut graph, NodeKind::XSpider),
        node(&mut graph, NodeKind::XSpider),
    ];
    let mut edges = vec![];
    for z in zs {
        for x in xs {
            edges.push(graph.add_edge(z, x, EdgeKind::Plain).unwrap());
        }
    }
    let candidate = snapshot(
        &graph,
        RuleId::Bialgebra,
        Target::Edge(edges[0]),
        &[zs[0], zs[1], xs[0], xs[1]],
    )
    .unwrap();
    let before = graph.clone();
    assert_eq!(
        algebra::apply(&mut graph, &candidate),
        Err(Error::RewriteInvariantViolation)
    );
    assert_eq!(graph, before);
}
#[test]
fn common_neighbors_of_the_wrong_colour_do_not_match_bialgebra() {
    let mut graph = Graph::default();
    let z = node(&mut graph, NodeKind::ZSpider);
    let a = node(&mut graph, NodeKind::XSpider);
    let b = node(&mut graph, NodeKind::XSpider);
    let c = node(&mut graph, NodeKind::XSpider);
    for [u, v] in [[z, a], [z, b], [a, c], [b, c]] {
        graph.add_edge(u, v, EdgeKind::Plain).unwrap();
    }
    assert!(find_matches(&graph, RuleId::Bialgebra).unwrap().is_empty());
}

#[test]
fn malformed_cross_site_bialgebra_is_rejected_without_a_public_commit() {
    let mut space = crate::EuclideanSpace::new(1);
    let p = space
        .add_site(crate::Point::new(vec![0.]).unwrap())
        .unwrap();
    let q = space
        .add_site(crate::Point::new(vec![1.]).unwrap())
        .unwrap();
    let mut graph = Graph::new(space);
    let z0 = graph
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let z1 = graph
        .add_node(NodeKind::ZSpider, q, Some(RationalPhase::ZERO))
        .unwrap();
    let x0 = graph
        .add_node(NodeKind::XSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let x1 = graph
        .add_node(NodeKind::XSpider, q, Some(RationalPhase::ZERO))
        .unwrap();
    let nodes = [z0, z1, x0, x1];
    let mut internal = vec![];
    for z in [z0, z1] {
        for x in [x0, x1] {
            internal.push(graph.add_edge(z, x, EdgeKind::Transport).unwrap());
        }
    }
    let mut boundaries = vec![];
    for (id, site) in [(z0, p), (z1, q), (x0, p), (x1, q)] {
        let b = graph.add_node(NodeKind::Boundary, site, None).unwrap();
        graph.add_edge(id, b, EdgeKind::Plain).unwrap();
        boundaries.push(b);
    }
    graph
        .set_boundaries(boundaries[..2].to_vec(), boundaries[2..].to_vec())
        .unwrap();
    let candidate = snapshot(&graph, RuleId::Bialgebra, Target::Edge(internal[0]), &nodes).unwrap();
    let before = graph.clone();
    assert_eq!(
        apply(&mut graph, &candidate, Verification::default()),
        Err(Error::StaleRewriteMatch)
    );
    assert_eq!(graph, before);
    let mut invalid_scratch = graph.clone();
    assert_eq!(
        algebra::apply(&mut invalid_scratch, &candidate),
        Err(Error::NonLocalEdge)
    );
}

#[test]
fn relocation_certificates_reject_forged_intervals_independently_of_semantics() {
    let mut space = crate::EuclideanSpace::new(1);
    let p = space
        .add_site(crate::Point::new(vec![0.]).unwrap())
        .unwrap();
    let q = space
        .add_site(crate::Point::new(vec![1.]).unwrap())
        .unwrap();
    let mut graph = Graph::new(space);
    // A spider at 1 with one leg to 0 moves to 0; an unrelated wire of length one stays.
    let zero = Some(RationalPhase::ZERO);
    let z = graph.add_node(NodeKind::ZSpider, q, zero).unwrap();
    let [out, a] = [0; 2].map(|_| graph.add_node(NodeKind::Boundary, p, None).unwrap());
    let b = graph.add_node(NodeKind::Boundary, q, None).unwrap();
    graph.add_edge(z, out, EdgeKind::Transport).unwrap();
    graph.add_edge(a, b, EdgeKind::Transport).unwrap();
    graph.set_boundaries(vec![a], vec![b, out]).unwrap();
    let terms = transport_terms(&graph).unwrap();
    let boundary = boundaries(&graph).unwrap();
    let lower = term_bounds(&graph, &terms[..1]).unwrap().lower;
    let mut moved = graph.clone();
    moved.relocate_node(z, p).unwrap();
    let audit = |before: f64, after: f64| {
        let relation = CostRelation::IntervalBound {
            before_lower_bits: before.to_bits(),
            after_upper_bits: after.to_bits(),
        };
        let skipped = Verification::NotRequested;
        audit_change(relation, &moved, &boundary, &terms, None, skipped).map(|audit| audit.cost)
    };
    let honest = audit(lower, 0.).unwrap();
    assert_eq!(
        (honest.removed, honest.added),
        (terms[..1].to_vec(), vec![])
    );
    for (before, after) in [(2., 0.), (lower, 0.5)] {
        assert_eq!(audit(before, after), Err(Error::RewriteInvariantViolation));
    }
    for (a, b) in [(f64::NAN, 0.), (1., f64::INFINITY), (1., -1.), (1., 1.)] {
        assert!(!cost_compatible(
            &CostRelation::IntervalBound {
                before_lower_bits: a.to_bits(),
                after_upper_bits: b.to_bits()
            },
            &[],
            &[]
        ));
    }
}

#[test]
fn relocation_uses_the_same_snapshot_and_commit_gate_as_other_rules() {
    let mut space = crate::EuclideanSpace::new(1);
    let a = space
        .add_site(crate::Point::new(vec![0.]).unwrap())
        .unwrap();
    let b = space
        .add_site(crate::Point::new(vec![1.]).unwrap())
        .unwrap();
    let mut graph = Graph::new(space);
    let z = graph
        .add_node(
            NodeKind::ZSpider,
            b,
            Some(RationalPhase::new(1, 4).unwrap()),
        )
        .unwrap();
    let out = graph.add_node(NodeKind::Boundary, a, None).unwrap();
    graph.add_edge(z, out, EdgeKind::Transport).unwrap();
    graph.set_boundaries(vec![], vec![out]).unwrap();
    let expected = crate::evaluate(&graph, Default::default()).unwrap();
    let candidate = find_matches(&graph, RuleId::Relocate).unwrap().remove(0);
    assert_eq!(candidate.rule().as_str(), "GEO_RELOCATE");
    let report = apply(&mut graph, &candidate, Verification::default()).unwrap();
    assert!(matches!(
        report.cost.relation,
        CostRelation::IntervalBound { .. }
    ));
    assert_eq!(
        crate::evaluate(&graph, Default::default()).unwrap(),
        expected
    );
}

#[test]
fn relocation_rejects_hadamard_incidences_equal_cost_and_unavailable_bounds() {
    let mut space = crate::EuclideanSpace::new(1);
    let a = space
        .add_site(crate::Point::new(vec![0.]).unwrap())
        .unwrap();
    let b = space
        .add_site(crate::Point::new(vec![1.]).unwrap())
        .unwrap();
    let c = space
        .add_site(crate::Point::new(vec![-1.]).unwrap())
        .unwrap();
    let mut g = Graph::new(space);
    let z = g
        .add_node(NodeKind::ZSpider, b, Some(RationalPhase::ZERO))
        .unwrap();
    let out = g.add_node(NodeKind::Boundary, a, None).unwrap();
    g.add_edge(z, out, EdgeKind::Transport).unwrap();
    g.set_boundaries(vec![], vec![out]).unwrap();
    assert!(
        match_target(&g, RuleId::Relocate, Target::Relocate(z, c))
            .unwrap()
            .is_none()
    );
    g.relocate_node(z, a).unwrap();
    let edge = g.edges().next().unwrap().0;
    g.set_edge_kind(edge, EdgeKind::Hadamard).unwrap();
    assert!(
        match_target(&g, RuleId::Relocate, Target::Relocate(z, b))
            .unwrap()
            .is_none()
    );
    let mut space = crate::EuclideanSpace::new(1);
    let a = space
        .add_site(crate::Point::new(vec![f64::MAX]).unwrap())
        .unwrap();
    let b = space
        .add_site(crate::Point::new(vec![-f64::MAX]).unwrap())
        .unwrap();
    let mut g = Graph::new(space);
    let z = g
        .add_node(NodeKind::ZSpider, a, Some(RationalPhase::ZERO))
        .unwrap();
    let out = g.add_node(NodeKind::Boundary, b, None).unwrap();
    g.add_edge(z, out, EdgeKind::Transport).unwrap();
    g.set_boundaries(vec![], vec![out]).unwrap();
    assert!(
        match_target(&g, RuleId::Relocate, Target::Relocate(z, b))
            .unwrap()
            .is_none()
    );
}
