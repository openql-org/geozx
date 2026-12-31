// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

use geozx::*;

#[test]
fn phase_examples_and_signs() {
    for (n, d, a, b) in [
        (0, 1, 0, 1),
        (1, 1, 1, 1),
        (1, 4, 1, 4),
        (-1, 4, 7, 4),
        (2, 1, 0, 1),
        (2, 8, 1, 4),
        (1, -4, 7, 4),
        (-1, -4, 1, 4),
    ] {
        let p = RationalPhase::new(n, d).unwrap();
        assert_eq!((p.numerator(), p.denominator()), (a, b));
    }
    assert_eq!(RationalPhase::default(), RationalPhase::ZERO);
    assert_eq!(RationalPhase::new(1, 0), Err(Error::ZeroDenominator));
    assert_eq!(
        RationalPhase::new(1, i128::MAX),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(
        RationalPhase::new(1, i128::MIN),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(
        RationalPhase::new(i128::MIN, i128::MIN).unwrap(),
        RationalPhase::new(1, 1).unwrap()
    );
    assert_eq!(
        RationalPhase::new(0, i128::MIN).unwrap(),
        RationalPhase::ZERO
    );
    assert_eq!(
        RationalPhase::new(i128::MIN, 1).unwrap(),
        RationalPhase::ZERO
    );
}
#[test]
fn phase_finite_enumeration() {
    for d in 1..16 {
        for n in -32..32 {
            let p = RationalPhase::new(n, d).unwrap();
            assert_eq!(p, RationalPhase::new(n + 2 * d, d).unwrap());
            assert_eq!(p, RationalPhase::new(3 * n, 3 * d).unwrap());
            for m in -8..8 {
                assert_eq!(
                    p.checked_add(RationalPhase::new(m, d).unwrap()).unwrap(),
                    RationalPhase::new(n + m, d).unwrap()
                );
            }
        }
    }
    let a = RationalPhase::new(1, i128::MAX / 2).unwrap();
    let b = RationalPhase::new(1, i128::MAX / 2 - 1).unwrap();
    assert_eq!(a.checked_add(b), Err(Error::ArithmeticOverflow));
}
#[test]
fn spaces_preserve_identity_and_validate_coordinates() {
    let mut zero = EuclideanSpace::new(0);
    assert_eq!(
        zero.site(zero.standard_site().unwrap())
            .unwrap()
            .coordinates(),
        &[]
    );
    assert_eq!(
        zero.add_site(Point::new(vec![]).unwrap()),
        Err(Error::ZeroDimensionalSite)
    );
    for k in 1..=3 {
        let mut s = EuclideanSpace::new(k);
        let p = Point::new(vec![-1.; k]).unwrap();
        let a = s.add_site(p.clone()).unwrap();
        let b = s.add_site(p).unwrap();
        assert_ne!(a, b);
        assert_eq!(s.site(a), s.site(b));
        assert!(matches!(
            s.add_site(Point::new(vec![]).unwrap()),
            Err(Error::DimensionMismatch { .. })
        ));
        s.validate().unwrap();
    }
    for x in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert_eq!(Point::new(vec![x]), Err(Error::NonFiniteCoordinate));
    }
}
#[test]
fn multiedges_loops_and_stale_ids() {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let a = g
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let b = g
        .add_node(NodeKind::XSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let e = g.add_edge(a, b, EdgeKind::Plain).unwrap();
    let f = g.add_edge(a, b, EdgeKind::Hadamard).unwrap();
    let l = g.add_edge(a, a, EdgeKind::Plain).unwrap();
    assert_ne!(e, f);
    assert_eq!(g.ports(a).unwrap().len(), 4);
    assert!(g.ports(a).unwrap().contains(&Port { edge: l, end: 0 }));
    assert!(g.ports(a).unwrap().contains(&Port { edge: l, end: 1 }));
    g.validate().unwrap();
    g.remove_edge(e).unwrap();
    assert!(g.add_edge(a, b, EdgeKind::Plain).unwrap().index() > e.index());
    assert_eq!(g.edge(e), Err(Error::UnknownEdge));
    g.remove_node(a).unwrap();
    assert_eq!(g.edges().count(), 0);
    assert!(
        g.add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
            .unwrap()
            .index()
            > a.index()
    );
    assert_eq!(g.node(a), Err(Error::UnknownNode));
}
#[test]
fn boundary_order_arity_and_atomic_errors() {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let mut b = vec![];
    for _ in 0..4 {
        b.push(g.add_node(NodeKind::Boundary, p, None).unwrap());
    }
    g.add_edge(b[0], b[1], EdgeKind::Plain).unwrap();
    g.add_edge(b[2], b[3], EdgeKind::Plain).unwrap();
    assert_eq!(g.validate(), Err(Error::InvalidBoundary));
    g.set_boundaries(vec![b[2], b[0]], vec![b[3], b[1]])
        .unwrap();
    g.validate().unwrap();
    assert_eq!(g.inputs(), &[b[2], b[0]]);
    assert_eq!(g.outputs(), &[b[3], b[1]]);
    assert_eq!(
        g.set_boundaries(vec![b[0], b[0]], vec![]),
        Err(Error::InvalidBoundary)
    );
    assert_eq!(g.inputs(), &[b[2], b[0]]);
    let h = g.add_node(NodeKind::Hadamard, p, None).unwrap();
    assert_eq!(
        g.validate(),
        Err(Error::InvalidArity {
            expected: 2,
            actual: 0
        })
    );
    g.add_edge(h, h, EdgeKind::Plain).unwrap();
    g.validate().unwrap();
    let id = g.add_node(NodeKind::Identity, p, None).unwrap();
    assert_eq!(
        g.validate(),
        Err(Error::InvalidArity {
            expected: 2,
            actual: 0
        })
    );
    g.add_edge(id, id, EdgeKind::Plain).unwrap();
    g.validate().unwrap();
    g.add_edge(b[0], h, EdgeKind::Plain).unwrap();
    assert!(matches!(
        g.validate(),
        Err(Error::InvalidArity {
            expected: 1,
            actual: 2
        })
    ));
}
#[test]
fn site_checks_phase_checks_and_layout_separation() {
    let mut s = EuclideanSpace::new(2);
    let p = s.add_site(Point::new(vec![0., 0.]).unwrap()).unwrap();
    let q = s.add_site(Point::new(vec![0., 0.]).unwrap()).unwrap();
    let mut g = Graph::new(s);
    assert_eq!(
        g.add_node(NodeKind::ZSpider, p, None),
        Err(Error::InvalidPhase)
    );
    assert_eq!(
        g.add_node(NodeKind::Hadamard, p, Some(RationalPhase::ZERO)),
        Err(Error::InvalidPhase)
    );
    let a = g
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let b = g
        .add_node(NodeKind::ZSpider, q, Some(RationalPhase::ZERO))
        .unwrap();
    for kind in [EdgeKind::Plain, EdgeKind::Hadamard] {
        assert_eq!(g.add_edge(a, b, kind), Err(Error::NonLocalEdge));
    }
    g.add_edge(a, b, EdgeKind::Transport).unwrap();
    g.set_layout(a, Some(LayoutPoint::new(42., -7.).unwrap()))
        .unwrap();
    assert_eq!(g.space().site(p).unwrap().coordinates(), &[0., 0.]);
    assert_eq!(
        LayoutPoint::new(f64::NAN, 0.),
        Err(Error::NonFiniteCoordinate)
    );
    g.validate().unwrap();
    let empty = Graph::new(EuclideanSpace::new(1));
    let mut empty = empty;
    assert_eq!(
        empty.add_node(NodeKind::Boundary, p, None),
        Err(Error::UnknownSite)
    );
}
