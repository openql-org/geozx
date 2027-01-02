// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Accessors, diagnostics, extreme values, and stale references of the basic types.
use geozx::rewrite::*;
use geozx::*;

#[test]
fn metadata_and_accessors_preserve_exact_values() {
    let mut graph = Graph::new(EuclideanSpace::new(2));
    assert_eq!(graph.space().dimension(), 2);
    assert_eq!(graph.space().standard_site(), None);
    let p = graph
        .space_mut()
        .add_site(Point::new(vec![3., -4.]).unwrap())
        .unwrap();
    assert_eq!(p.index(), 0);
    assert_eq!(
        graph
            .space()
            .sites()
            .map(|(id, point)| (id.index(), point.coordinates().to_vec()))
            .collect::<Vec<_>>(),
        vec![(0, vec![3., -4.])]
    );
    let layout = LayoutPoint::new(-2., 5.).unwrap();
    assert_eq!(layout.coordinates(), [-2., 5.]);
    let n = Cyclotomic8::new([6, 0, -2, 0], 3);
    assert_eq!(n.coefficients(), [3, 0, -1, 0]);
    assert_eq!(n.exponent(), 2);
    assert_eq!(Cyclotomic8::default(), Cyclotomic8::ZERO);
    let limits = EvaluationLimits::default();
    let matrix = Matrix::new(1, 0, vec![Cyclotomic8::ONE, Cyclotomic8::ZERO], limits).unwrap();
    assert_eq!(matrix.inputs(), 1);
    assert_eq!(matrix.outputs(), 0);
    assert_eq!(matrix.get(0, 1), Some(Cyclotomic8::ZERO));
    assert_eq!(matrix.get(0, 2), None);
    assert_eq!(
        [
            RuleId::ZFusion,
            RuleId::XFusion,
            RuleId::Identity,
            RuleId::HH
        ]
        .map(RuleId::as_str),
        ["ZX_Z_FUSION", "ZX_X_FUSION", "ZX_IDENTITY", "ZX_HH"]
    );
}

#[test]
fn errors_have_stable_human_readable_diagnostics() {
    assert_eq!(Error::ArithmeticOverflow.to_string(), "ArithmeticOverflow");
    assert_eq!(
        Error::DimensionMismatch {
            expected: 2,
            actual: 1
        }
        .to_string(),
        "DimensionMismatch { expected: 2, actual: 1 }"
    );
    let error: &dyn std::error::Error = &Error::UnsupportedPhase;
    assert!(error.source().is_none());
}

#[test]
fn layout_rejects_both_invalid_axes() {
    for invalid in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert_eq!(
            LayoutPoint::new(invalid, 0.),
            Err(Error::NonFiniteCoordinate)
        );
        assert_eq!(
            LayoutPoint::new(0., invalid),
            Err(Error::NonFiniteCoordinate)
        );
    }
}

#[test]
fn stale_node_and_edge_operations_return_typed_errors() {
    let mut graph = Graph::default();
    let site = graph.space().standard_site().unwrap();
    let a = graph
        .add_node(NodeKind::ZSpider, site, Some(RationalPhase::ZERO))
        .unwrap();
    let b = graph
        .add_node(NodeKind::XSpider, site, Some(RationalPhase::ZERO))
        .unwrap();
    let edge = graph.add_edge(a, b, EdgeKind::Plain).unwrap();
    graph.remove_edge(edge).unwrap();
    graph.remove_node(a).unwrap();
    let before = graph.clone();
    assert_eq!(graph.set_layout(a, None), Err(Error::UnknownNode));
    assert_eq!(
        graph.add_edge(a, b, EdgeKind::Plain),
        Err(Error::UnknownNode)
    );
    assert_eq!(
        graph.add_edge(b, a, EdgeKind::Plain),
        Err(Error::UnknownNode)
    );
    assert_eq!(graph.remove_node(a), Err(Error::UnknownNode));
    assert_eq!(graph.remove_edge(edge), Err(Error::UnknownEdge));
    assert_eq!(graph.ports(a), Err(Error::UnknownNode));
    assert_eq!(
        graph.set_boundaries(vec![a], vec![]),
        Err(Error::UnknownNode)
    );
    assert_eq!(
        graph.set_boundaries(vec![b], vec![]),
        Err(Error::InvalidBoundary)
    );
    assert_eq!(graph, before);
}

#[test]
fn phase_sign_and_intermediate_numerator_overflow_are_explicit() {
    assert_eq!(
        RationalPhase::new(i128::MIN, -1),
        Err(Error::ArithmeticOverflow)
    );
    let d = i128::MAX / 2;
    let a = RationalPhase::new(2 * d - 1, d).unwrap();
    let b = RationalPhase::new(1, d - 1).unwrap();
    assert_eq!(a.checked_add(b), Err(Error::ArithmeticOverflow));
}

#[test]
fn scalar_extreme_alignment_and_each_conjugation_overflow() {
    let tiny = Cyclotomic8::new([1, 0, 0, 0], 127);
    let result = Cyclotomic8::integer(-1).checked_add(tiny).unwrap();
    assert_eq!(result.coefficients(), [i128::MIN + 1, 0, 0, 0]);
    assert_eq!(result.exponent(), 127);
    assert_eq!(
        tiny.checked_add(Cyclotomic8::ONE),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(
        Cyclotomic8::ONE.checked_sub(Cyclotomic8::integer(i128::MIN)),
        Err(Error::ArithmeticOverflow)
    );
    for i in 1..4 {
        let mut c = [0; 4];
        c[i] = i128::MIN;
        assert_eq!(
            Cyclotomic8::new(c, 0).conjugate(),
            Err(Error::ArithmeticOverflow)
        );
    }
    assert_eq!(
        Cyclotomic8::new([i128::MAX, i128::MAX, 0, 0], 0)
            .checked_mul(Cyclotomic8::new([1, 1, 0, 0], 0)),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(
        Cyclotomic8::integer(i128::MIN).checked_mul(Cyclotomic8::new([0, 1, 0, 1], 0)),
        Ok(Cyclotomic8::new([0, i128::MIN, 0, i128::MIN], 0))
    );
    assert_eq!(
        Cyclotomic8::ZERO.checked_add(Cyclotomic8::new([1, 0, 0, 0], u32::MAX)),
        Ok(Cyclotomic8::new([1, 0, 0, 0], u32::MAX))
    );
}

#[test]
fn matrix_arithmetic_failures_do_not_modify_inputs() {
    let limits = EvaluationLimits::default();
    let scalar = |v| Matrix::new(0, 0, vec![Cyclotomic8::integer(v)], limits).unwrap();
    let large = scalar(i128::MAX);
    let two = scalar(2);
    assert_eq!(large.compose(&two, limits), Err(Error::ArithmeticOverflow));
    assert_eq!(large.tensor(&two, limits), Err(Error::ArithmeticOverflow));
    assert_eq!(large.data(), &[Cyclotomic8::integer(i128::MAX)]);
    let a = Matrix::new(1, 0, vec![Cyclotomic8::integer(i128::MAX); 2], limits).unwrap();
    let b = Matrix::new(0, 1, vec![Cyclotomic8::ONE; 2], limits).unwrap();
    assert_eq!(a.compose(&b, limits), Err(Error::ArithmeticOverflow));
    assert_eq!(
        a.compose(
            &b,
            EvaluationLimits {
                max_entries: 0,
                ..limits
            }
        ),
        Err(Error::EvaluationLimit(Some("max_entries")))
    );
    assert_eq!(
        Matrix::new(usize::BITS as usize, 0, vec![], limits),
        Err(Error::EvaluationLimit(None))
    );
}

#[test]
fn evaluation_propagates_invalid_graph_and_scalar_overflow() {
    let mut graph = Graph::default();
    let p = graph.space().standard_site().unwrap();
    let a = graph.add_node(NodeKind::Identity, p, None).unwrap();
    let before = graph.clone();
    assert_eq!(
        evaluate(&graph, EvaluationLimits::default()),
        Err(Error::InvalidArity {
            expected: 2,
            actual: 0
        })
    );
    assert_eq!(graph, before);
    graph.add_edge(a, a, EdgeKind::Plain).unwrap();
    graph
        .multiply_scalar(Cyclotomic8::integer(i128::MAX))
        .unwrap();
    assert_eq!(
        evaluate(&graph, EvaluationLimits::default()),
        Err(Error::ArithmeticOverflow)
    );
    let mut graph = Graph::default();
    let p = graph.space().standard_site().unwrap();
    graph
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    graph
        .multiply_scalar(Cyclotomic8::integer(i128::MAX))
        .unwrap();
    assert_eq!(
        evaluate(&graph, EvaluationLimits::default()),
        Err(Error::ArithmeticOverflow)
    );
}

#[test]
fn match_metadata_and_invalid_graph_rejection_are_consistent() {
    let mut graph = Graph::default();
    let p = graph.space().standard_site().unwrap();
    let a = graph
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let b = graph
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    graph.add_edge(a, b, EdgeKind::Plain).unwrap();
    let candidate = find_matches(&graph, RuleId::ZFusion).unwrap().remove(0);
    assert_eq!(candidate.rule(), RuleId::ZFusion);
    graph.add_node(NodeKind::Identity, p, None).unwrap();
    let before = graph.clone();
    let arity = Error::InvalidArity {
        expected: 2,
        actual: 0,
    };
    assert_eq!(find_matches(&graph, RuleId::HH), Err(arity.clone()));
    assert_eq!(check_preconditions(&graph, &candidate), Err(arity.clone()));
    assert_eq!(
        simplify(&mut graph, &RuleId::ALL, 10, Verification::default()),
        Err(arity)
    );
    assert_eq!(graph, before);
}

#[test]
fn geometric_rule_ids_are_stable() {
    assert_eq!(
        RuleId::GEOMETRIC.map(RuleId::as_str),
        ["GEO_TRANSPORT_DIRECT", "GEO_TRANSPORT_ID", "GEO_RELOCATE"]
    );
    assert_eq!(
        RuleId::ALL.len(),
        RuleId::ZX.len() + RuleId::GEOMETRIC.len()
    );
}
