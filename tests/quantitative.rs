// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

use geozx::quantitative::*;
use geozx::rewrite::{self, CostRelation, RuleId, StopReason};
use geozx::*;

fn limits() -> EvaluationLimits {
    EvaluationLimits {
        max_work: 100_000_000,
        ..EvaluationLimits::default()
    }
}
fn policy() -> NumericalPolicy {
    NumericalPolicy::default()
}
fn space() -> (EuclideanSpace, Vec<SiteId>) {
    let mut space = EuclideanSpace::new(1);
    let mut s = vec![];
    for x in [0., 1., 2., 3., 4.] {
        s.push(space.add_site(Point::new(vec![x]).unwrap()).unwrap());
    }
    (space, s)
}
fn wire(space: &EuclideanSpace, a: SiteId, b: SiteId) -> Graph {
    let mut g = Graph::new(space.clone());
    let i = g.add_node(NodeKind::Boundary, a, None).unwrap();
    let o = g.add_node(NodeKind::Boundary, b, None).unwrap();
    g.add_edge(
        i,
        o,
        if a == b {
            EdgeKind::Plain
        } else {
            EdgeKind::Transport
        },
    )
    .unwrap();
    g.set_boundaries(vec![i], vec![o]).unwrap();
    g
}
fn path(space: &EuclideanSpace, p: SiteId, q: SiteId, r: SiteId) -> Graph {
    let mut g = Graph::new(space.clone());
    let i = g.add_node(NodeKind::Boundary, p, None).unwrap();
    let middle = g.add_node(NodeKind::Identity, q, None).unwrap();
    let o = g.add_node(NodeKind::Boundary, r, None).unwrap();
    g.add_edge(i, middle, EdgeKind::Transport).unwrap();
    g.add_edge(middle, o, EdgeKind::Transport).unwrap();
    g.set_boundaries(vec![i], vec![o]).unwrap();
    g
}
fn distance(result: &QuantitativeComparison) -> f64 {
    if let DirectedDistance::FiniteEstimate(x) = result.distance {
        x
    } else {
        panic!("expected finite estimate: {:?}", result.distance)
    }
}
#[test]
fn directed_distance_is_asymmetric_and_does_not_imply_a_rewrite() {
    let (s, p) = space();
    let a = wire(&s, p[0], p[2]);
    let b = path(&s, p[0], p[3], p[2]);
    let forward = compare(&a, &b, limits(), policy()).unwrap();
    let reverse = compare(&b, &a, limits(), policy()).unwrap();
    assert_eq!(forward.semantics, SemanticRelation::Equal);
    assert_eq!(distance(&forward), 2.);
    assert_eq!(distance(&reverse), 0.);
    assert_eq!(forward.costs.ordering, NumericalOrdering::EstimatedIncrease);
    assert_eq!(reverse.costs.ordering, NumericalOrdering::EstimatedDecrease);
    // The direct diagram has no applicable rule even though the reverse distance is zero.
    assert!(
        rewrite::find_matches(&a, RuleId::TransportDirect)
            .unwrap()
            .is_empty()
    );
    assert_eq!(
        compare(&a, &a, limits(), policy()).unwrap().costs.ordering,
        NumericalOrdering::WithinTolerance
    );
}
#[test]
fn semantic_difference_is_infinite_even_when_costs_match() {
    let a = Graph::default();
    let mut b = a.clone();
    b.multiply_scalar(Cyclotomic8::omega(1)).unwrap();
    let result = compare(&a, &b, limits(), policy()).unwrap();
    assert_eq!(result.semantics, SemanticRelation::Different);
    assert_eq!(result.distance, DirectedDistance::Infinite);
    assert_eq!(result.costs.delta, 0.);
    assert_eq!(
        compare_costs(&a, &b, policy()).unwrap().ordering,
        NumericalOrdering::WithinTolerance
    );
}
#[test]
fn unsupported_phases_limits_and_arithmetic_are_unknown_not_infinite() {
    let mut unknown = Graph::default();
    let p = unknown.space().standard_site().unwrap();
    unknown
        .add_node(
            NodeKind::ZSpider,
            p,
            Some(RationalPhase::new(1, 3).unwrap()),
        )
        .unwrap();
    let supported = Graph::default();
    for (a, b) in [(&unknown, &supported), (&supported, &unknown)] {
        let result = compare(a, b, limits(), policy()).unwrap();
        assert_eq!(
            result.semantics,
            SemanticRelation::Unknown(Error::UnsupportedPhase)
        );
        assert_eq!(
            result.distance,
            DirectedDistance::Unknown(Error::UnsupportedPhase)
        );
    }
    let tiny = EvaluationLimits {
        max_work: 0,
        ..limits()
    };
    assert_eq!(
        semantic_equal(&supported, &supported, tiny),
        Ok(SemanticRelation::Unknown(Error::EvaluationLimit(Some(
            "max_work"
        ))))
    );
    let mut overflow = Graph::default();
    overflow
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    overflow
        .multiply_scalar(Cyclotomic8::integer(i128::MAX))
        .unwrap();
    assert_eq!(
        semantic_equal(&overflow, &supported, limits()),
        Ok(SemanticRelation::Unknown(Error::ArithmeticOverflow))
    );
}
#[test]
fn interface_types_include_site_identity_coordinates_dimension_and_order() {
    let (s, p) = space();
    let a = wire(&s, p[0], p[2]);
    let b = wire(&s, p[1], p[2]);
    assert_eq!(
        semantic_equal(&a, &b, limits()),
        Err(Error::BoundaryTypeMismatch)
    );
    let higher = a.isometric_embed(2).unwrap();
    assert_eq!(
        semantic_equal(&a, &higher, limits()),
        Err(Error::BoundaryTypeMismatch)
    );
    assert_eq!(
        semantic_equal(&a, &Graph::new(s.clone()), limits()),
        Err(Error::BoundaryTypeMismatch)
    );
    let mut state = Graph::new(s.clone());
    let v = state
        .add_node(NodeKind::ZSpider, p[0], Some(RationalPhase::ZERO))
        .unwrap();
    let b = state.add_node(NodeKind::Boundary, p[0], None).unwrap();
    state.add_edge(v, b, EdgeKind::Plain).unwrap();
    state.set_boundaries(vec![], vec![b]).unwrap();
    assert_eq!(
        semantic_equal(&Graph::new(s.clone()), &state, limits()),
        Err(Error::BoundaryTypeMismatch)
    );
    let mut other = EuclideanSpace::new(1);
    let q = other.add_site(Point::new(vec![99.]).unwrap()).unwrap();
    let other = wire(&other, q, q);
    let at_p = wire(&s, p[0], p[0]);
    assert_eq!(
        semantic_equal(&at_p, &other, limits()),
        Err(Error::BoundaryTypeMismatch)
    );
    let mut coincident = EuclideanSpace::new(1);
    let q = coincident.add_site(Point::new(vec![0.]).unwrap()).unwrap();
    let r = coincident.add_site(Point::new(vec![0.]).unwrap()).unwrap();
    assert_eq!(
        semantic_equal(&wire(&coincident, q, q), &wire(&coincident, r, r), limits()),
        Err(Error::BoundaryTypeMismatch)
    );
}
#[test]
fn numerical_tolerance_is_recorded_but_never_clips_positive_distance() {
    let (s, p) = space();
    let a = wire(&s, p[0], p[2]);
    let b = path(&s, p[0], p[3], p[2]);
    let tolerance = NumericalPolicy::new(3., 0.).unwrap();
    assert_eq!(tolerance.absolute(), 3.);
    assert_eq!(tolerance.relative(), 0.);
    let result = compare(&a, &b, limits(), tolerance).unwrap();
    assert_eq!(result.costs.policy, tolerance);
    assert_eq!(result.costs.tolerance, 3.);
    assert_eq!(result.costs.ordering, NumericalOrdering::WithinTolerance);
    assert_eq!(distance(&result), 2.);
    for (a, r) in [
        (f64::NAN, 0.),
        (0., f64::NAN),
        (f64::INFINITY, 0.),
        (0., f64::INFINITY),
        (-1., 0.),
        (0., -1.),
    ] {
        assert_eq!(NumericalPolicy::new(a, r), Err(Error::InvalidTolerance));
    }
    let extreme = NumericalPolicy::new(0., f64::MAX).unwrap();
    assert_eq!(compare_costs(&a, &b, extreme), Err(Error::GeometryOverflow));
}
#[test]
fn directed_triangle_and_common_context_properties_hold_on_explicit_examples() {
    let (s, p) = space();
    let maps = [
        wire(&s, p[0], p[2]),
        path(&s, p[0], p[3], p[2]),
        path(&s, p[0], p[4], p[2]),
    ];
    for a in &maps {
        for b in &maps {
            for c in &maps {
                let ab = distance(&compare(a, b, limits(), policy()).unwrap());
                let bc = distance(&compare(b, c, limits(), policy()).unwrap());
                let ac = distance(&compare(a, c, limits(), policy()).unwrap());
                assert!(ac <= ab + bc);
            }
        }
    }
    let context = wire(&s, p[2], p[4]);
    let tensor_context = wire(&s, p[0], p[0]);
    let ab = distance(&compare(&maps[0], &maps[1], limits(), policy()).unwrap());
    let serial = compare(
        &context.compose(&maps[0]).unwrap(),
        &context.compose(&maps[1]).unwrap(),
        limits(),
        policy(),
    )
    .unwrap();
    assert_eq!(distance(&serial), ab);
    let parallel = compare(
        &maps[0].tensor(&tensor_context).unwrap(),
        &maps[1].tensor(&tensor_context).unwrap(),
        limits(),
        policy(),
    )
    .unwrap();
    assert_eq!(distance(&parallel), ab);
    let a_then = context.compose(&maps[0]).unwrap();
    assert_eq!(
        wire_cost(&a_then).unwrap().value,
        wire_cost(&context).unwrap().value + wire_cost(&maps[0]).unwrap().value
    );
}
#[test]
fn nonfaithful_composition_can_identify_previously_different_scalars() {
    let a = Graph::default();
    let mut b = a.clone();
    b.multiply_scalar(Cyclotomic8::integer(2)).unwrap();
    let mut zero = Graph::default();
    zero.multiply_scalar(Cyclotomic8::ZERO).unwrap();
    assert_eq!(
        compare(&a, &b, limits(), policy()).unwrap().distance,
        DirectedDistance::Infinite
    );
    let result = compare(
        &zero.compose(&a).unwrap(),
        &zero.compose(&b).unwrap(),
        limits(),
        policy(),
    )
    .unwrap();
    assert_eq!(result.semantics, SemanticRelation::Equal);
    assert_eq!(distance(&result), 0.);
}
#[test]
fn directed_rewrite_records_exact_semantics_certificate_and_numerical_trace() {
    let (s, p) = space();
    let mut graph = path(&s, p[0], p[3], p[2]);
    let before = graph.clone();
    let candidate = rewrite::find_matches(&graph, RuleId::TransportDirect)
        .unwrap()
        .remove(0);
    let result = apply_nonincreasing(&mut graph, &candidate, limits(), policy()).unwrap();
    assert_eq!(
        result.certificate,
        CostRelation::TriangleInequality { via: p[3] }
    );
    assert_eq!(result.costs.before.value, 4.);
    assert_eq!(result.costs.after.value, 2.);
    assert_eq!(result.costs.ordering, NumericalOrdering::EstimatedDecrease);
    assert_eq!(
        result.rewrite.semantics,
        rewrite::SemanticVerification::Exact
    );
    assert_eq!(
        semantic_equal(&before, &graph, limits()),
        Ok(SemanticRelation::Equal)
    );
    let after = graph.clone();
    assert_eq!(
        apply_nonincreasing(&mut graph, &candidate, limits(), policy()),
        Err(Error::StaleRewriteMatch)
    );
    assert_eq!(graph, after);
}
#[test]
fn directed_rewrite_and_sequence_failures_are_atomic() {
    let (s, p) = space();
    let mut graph = path(&s, p[0], p[3], p[2]);
    let candidate = rewrite::find_matches(&graph, RuleId::TransportDirect)
        .unwrap()
        .remove(0);
    let before = graph.clone();
    assert_eq!(
        apply_nonincreasing(
            &mut graph,
            &candidate,
            EvaluationLimits {
                max_work: 0,
                ..limits()
            },
            policy()
        ),
        Err(Error::EvaluationLimit(Some("max_work")))
    );
    assert_eq!(graph, before);
    assert_eq!(
        apply_nonincreasing(
            &mut graph,
            &candidate,
            limits(),
            NumericalPolicy::new(0., f64::MAX).unwrap()
        ),
        Err(Error::GeometryOverflow)
    );
    assert_eq!(graph, before);
    let mut unknown = Graph::default();
    let q = unknown.space().standard_site().unwrap();
    let a = unknown
        .add_node(
            NodeKind::ZSpider,
            q,
            Some(RationalPhase::new(1, 3).unwrap()),
        )
        .unwrap();
    let b = unknown
        .add_node(NodeKind::ZSpider, q, Some(RationalPhase::ZERO))
        .unwrap();
    unknown.add_edge(a, b, EdgeKind::Plain).unwrap();
    let before = unknown.clone();
    assert_eq!(
        simplify_nonincreasing(&mut unknown, &RuleId::ALL, 5, limits(), policy()),
        Err(Error::UnsupportedPhase)
    );
    assert_eq!(unknown, before);
}
#[test]
fn directed_simplification_has_a_step_cap_rule_selection_and_deterministic_trace() {
    let (s, p) = space();
    let graph = path(&s, p[0], p[3], p[2]);
    let mut a = graph.clone();
    let report = simplify_nonincreasing(&mut a, &RuleId::ALL, 0, limits(), policy()).unwrap();
    assert_eq!(report.stop, StopReason::StepLimit);
    assert_eq!(a, graph);
    let mut a = graph.clone();
    let report = simplify_nonincreasing(&mut a, &RuleId::ZX, 10, limits(), policy()).unwrap();
    assert_eq!(report.stop, StopReason::NoMatch);
    assert!(report.steps.is_empty());
    assert_eq!(a, graph);
    let mut a = graph.clone();
    let report = simplify_nonincreasing(&mut a, &RuleId::ALL, 10, limits(), policy()).unwrap();
    assert_eq!(report.stop, StopReason::NoMatch);
    assert_eq!(report.steps.len(), 1);
    let mut b = graph.clone();
    assert_eq!(
        simplify_nonincreasing(&mut b, &RuleId::ALL, 10, limits(), policy()).unwrap(),
        report
    );
    assert_eq!(a, b);
    assert_eq!(
        simplify_nonincreasing(&mut b, &[], 0, limits(), policy())
            .unwrap()
            .stop,
        StopReason::NoMatch
    );
}

#[test]
fn quantitative_apis_reject_invalid_graphs_before_any_mutation() {
    let (s, p) = space();
    let mut invalid = Graph::new(s.clone());
    invalid.add_node(NodeKind::Identity, p[0], None).unwrap();
    let valid = wire(&s, p[0], p[2]);
    let error = Error::InvalidArity {
        expected: 2,
        actual: 0,
    };
    assert_eq!(
        semantic_equal(&invalid, &valid, limits()),
        Err(error.clone())
    );
    assert_eq!(
        semantic_equal(&valid, &invalid, limits()),
        Err(error.clone())
    );
    assert_eq!(
        compare_costs(&invalid, &valid, policy()),
        Err(error.clone())
    );
    assert_eq!(
        compare_costs(&valid, &invalid, policy()),
        Err(error.clone())
    );
    assert_eq!(
        compare(&valid, &invalid, limits(), policy()),
        Err(error.clone())
    );
    let mut source = path(&s, p[0], p[3], p[2]);
    let candidate = rewrite::find_matches(&source, RuleId::TransportDirect)
        .unwrap()
        .remove(0);
    source.add_node(NodeKind::Identity, p[0], None).unwrap();
    let before = source.clone();
    assert_eq!(
        apply_nonincreasing(&mut source, &candidate, limits(), policy()),
        Err(error.clone())
    );
    assert_eq!(source, before);
    assert_eq!(
        simplify_nonincreasing(&mut invalid, &RuleId::ALL, 1, limits(), policy()),
        Err(error)
    );
}

#[test]
fn zero_distance_does_not_supply_a_derivation_to_an_expanded_diagram() {
    let space = EuclideanSpace::new(0);
    let p = space.standard_site().unwrap();
    let minimal = wire(&space, p, p);
    let expanded = path(&space, p, p, p);
    let result = compare(&minimal, &expanded, limits(), policy()).unwrap();
    assert_eq!(result.semantics, SemanticRelation::Equal);
    assert_eq!(distance(&result), 0.);
    for rule in RuleId::ALL {
        assert!(rewrite::find_matches(&minimal, rule).unwrap().is_empty());
    }
    assert_ne!(minimal, expanded);
}
