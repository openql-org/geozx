// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::*;

#[test]
fn phase_inverse_is_exact_for_general_rationals() {
    for d in 1..32 {
        for n in -64..64 {
            let p = RationalPhase::new(n, d).unwrap();
            assert_eq!(p.checked_add(p.negated()).unwrap(), RationalPhase::ZERO);
            assert_eq!(p.negated().negated(), p);
        }
    }
    let p = RationalPhase::new(1, i128::MAX / 2).unwrap();
    assert_eq!(p.negated().negated(), p);
}

#[test]
fn rectangular_matrix_conjugate_transpose_and_limits() {
    let limits = EvaluationLimits::default();
    let values = vec![
        Cyclotomic8::omega(1),
        Cyclotomic8::omega(3),
        Cyclotomic8::integer(2),
        Cyclotomic8::ZERO,
    ];
    let m = Matrix::new(2, 0, values.clone(), limits).unwrap();
    let a = m.adjoint(limits).unwrap();
    assert_eq!((a.inputs(), a.outputs()), (0, 2));
    assert_eq!(
        a.data(),
        values
            .iter()
            .map(|v| v.conjugate().unwrap())
            .collect::<Vec<_>>()
    );
    assert_eq!(a.adjoint(limits).unwrap(), m);
    for (limits, name) in [
        (
            EvaluationLimits {
                max_entries: 3,
                ..limits
            },
            "max_entries",
        ),
        (
            EvaluationLimits {
                max_work: 3,
                ..limits
            },
            "max_work",
        ),
    ] {
        assert_eq!(m.adjoint(limits), Err(Error::EvaluationLimit(Some(name))));
    }
    let bad = Matrix::new(
        0,
        0,
        vec![Cyclotomic8::new([0, 0, i128::MIN, 0], 0)],
        limits,
    )
    .unwrap();
    assert_eq!(bad.adjoint(limits), Err(Error::ArithmeticOverflow));
}

#[test]
fn graph_dagger_preserves_geometry_and_matches_matrix() {
    let limits = EvaluationLimits::default();
    for color in [NodeKind::ZSpider, NodeKind::XSpider] {
        let mut space = EuclideanSpace::new(1);
        let p = space.add_site(Point::new(vec![0.]).unwrap()).unwrap();
        let q = space.add_site(Point::new(vec![3.]).unwrap()).unwrap();
        let mut g = Graph::new(space);
        let i = g.add_node(NodeKind::Boundary, p, None).unwrap();
        let z = g
            .add_node(color, p, Some(RationalPhase::new(1, 4).unwrap()))
            .unwrap();
        let o = g.add_node(NodeKind::Boundary, q, None).unwrap();
        g.add_edge(i, z, EdgeKind::Hadamard).unwrap();
        g.add_edge(z, o, EdgeKind::Transport).unwrap();
        g.set_boundaries(vec![i], vec![o]).unwrap();
        g.set_layout(z, Some(LayoutPoint::new(4., 5.).unwrap()))
            .unwrap();
        g.multiply_scalar(Cyclotomic8::omega(1)).unwrap();
        let a = g.adjoint().unwrap();
        assert_eq!(a.adjoint().unwrap(), g);
        assert_eq!(a.inputs(), g.outputs());
        assert_eq!(a.edges().collect::<Vec<_>>(), g.edges().collect::<Vec<_>>());
        assert_eq!(wire_cost(&a).unwrap(), wire_cost(&g).unwrap());
        assert_eq!(
            evaluate(&a, limits).unwrap(),
            evaluate(&g, limits).unwrap().adjoint(limits).unwrap()
        );
        assert_eq!(
            evaluate_reference(&a, limits).unwrap(),
            evaluate(&a, limits).unwrap()
        );
        let general = g
            .add_node(
                NodeKind::ZSpider,
                p,
                Some(RationalPhase::new(1, 3).unwrap()),
            )
            .unwrap();
        assert_eq!(
            g.adjoint().unwrap().node(general).unwrap().phase,
            Some(RationalPhase::new(5, 3).unwrap())
        );
    }
}

#[test]
fn invalid_graph_and_scalar_overflow_leave_source_intact() {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    g.add_node(NodeKind::Boundary, p, None).unwrap();
    let original = g.clone();
    // The boundary node is in no ordered list.
    assert_eq!(g.adjoint(), Err(Error::InvalidBoundary));
    assert_eq!(g, original);
    let mut g = Graph::default();
    g.multiply_scalar(Cyclotomic8::new([0, 0, i128::MIN, 0], 0))
        .unwrap();
    let original = g.clone();
    assert_eq!(g.adjoint(), Err(Error::ArithmeticOverflow));
    assert_eq!(g, original);
}

#[test]
fn dagger_reverses_composition_and_preserves_tensor_order() {
    let l = EvaluationLimits::default();
    let mut z = Graph::default();
    let p = z.space().standard_site().unwrap();
    let i = z.add_node(NodeKind::Boundary, p, None).unwrap();
    let s = z
        .add_node(
            NodeKind::ZSpider,
            p,
            Some(RationalPhase::new(1, 4).unwrap()),
        )
        .unwrap();
    let o = z.add_node(NodeKind::Boundary, p, None).unwrap();
    z.add_edge(i, s, EdgeKind::Plain).unwrap();
    z.add_edge(s, o, EdgeKind::Plain).unwrap();
    z.set_boundaries(vec![i], vec![o]).unwrap();
    let mut h = Graph::default();
    let i = h.add_node(NodeKind::Boundary, p, None).unwrap();
    let o = h.add_node(NodeKind::Boundary, p, None).unwrap();
    h.add_edge(i, o, EdgeKind::Hadamard).unwrap();
    h.set_boundaries(vec![i], vec![o]).unwrap();
    let composed = z.compose(&h).unwrap();
    let reversed = h.adjoint().unwrap().compose(&z.adjoint().unwrap()).unwrap();
    assert_eq!(
        evaluate(&composed.adjoint().unwrap(), l).unwrap(),
        evaluate(&reversed, l).unwrap()
    );
    let m = evaluate(&composed, l).unwrap();
    let a = m.adjoint(l).unwrap();
    for row in 0..2 {
        for col in 0..2 {
            assert_eq!(
                a.get(row, col),
                Some(m.get(col, row).unwrap().conjugate().unwrap())
            );
        }
    }
    let tensor = z.tensor(&h).unwrap();
    let separate = z.adjoint().unwrap().tensor(&h.adjoint().unwrap()).unwrap();
    assert_eq!(
        evaluate(&tensor.adjoint().unwrap(), l).unwrap(),
        evaluate(&separate, l).unwrap()
    );
    let identity = z.adjoint().unwrap().compose(&z).unwrap();
    assert_eq!(
        evaluate(&identity, l).unwrap().data(),
        &[
            Cyclotomic8::ONE,
            Cyclotomic8::ZERO,
            Cyclotomic8::ZERO,
            Cyclotomic8::ONE
        ]
    );
}
