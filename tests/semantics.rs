// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

use geozx::*;
type C = Cyclotomic8;
fn limits() -> EvaluationLimits {
    EvaluationLimits::default()
}
fn eval(g: &Graph) -> Matrix {
    let fast = evaluate(g, limits()).unwrap();
    assert_eq!(fast, evaluate_reference(g, limits()).unwrap());
    fast
}
fn generator(kind: NodeKind, phase: Option<RationalPhase>, inputs: usize, outputs: usize) -> Graph {
    let mut g = Graph::default();
    let site = g.space().standard_site().unwrap();
    let v = g.add_node(kind, site, phase).unwrap();
    let mut boundary = vec![];
    for _ in 0..inputs + outputs {
        let b = g.add_node(NodeKind::Boundary, site, None).unwrap();
        g.add_edge(b, v, EdgeKind::Plain).unwrap();
        boundary.push(b);
    }
    g.set_boundaries(boundary[..inputs].to_vec(), boundary[inputs..].to_vec())
        .unwrap();
    g
}
fn spider(kind: NodeKind, n: i128, d: i128, inputs: usize, outputs: usize) -> Graph {
    generator(
        kind,
        Some(RationalPhase::new(n, d).unwrap()),
        inputs,
        outputs,
    )
}
fn expected(inputs: usize, outputs: usize, data: Vec<C>) -> Matrix {
    Matrix::new(inputs, outputs, data, limits()).unwrap()
}
#[test]
fn cyclotomic_identities_and_canonical_form() {
    let w = C::omega(1);
    let mut value = C::ONE;
    for _ in 0..4 {
        value = value.checked_mul(w).unwrap();
    }
    assert_eq!(value, C::integer(-1));
    for _ in 0..4 {
        value = value.checked_mul(w).unwrap();
    }
    assert_eq!(value, C::ONE);
    assert_eq!(
        C::omega(2).checked_mul(C::omega(2)).unwrap(),
        C::integer(-1)
    );
    assert_eq!(
        C::inv_sqrt_two().checked_mul(C::inv_sqrt_two()).unwrap(),
        C::new([1, 0, 0, 0], 1)
    );
    assert_eq!(C::new([4, 8, 0, -4], 3), C::new([1, 2, 0, -1], 1));
    assert_eq!(C::new([0; 4], u32::MAX), C::ZERO);
    for j in 0..8 {
        let w = C::omega(j);
        assert_eq!(w.conjugate().unwrap(), C::omega((8 - j) % 8));
        assert_eq!(w.checked_mul(w.conjugate().unwrap()).unwrap(), C::ONE);
    }
    let values = [
        C::ZERO,
        C::ONE,
        C::omega(1),
        C::omega(2),
        C::inv_sqrt_two(),
        C::new([1, -2, 3, -4], 3),
    ];
    for a in values {
        for b in values {
            for c in values {
                assert_eq!(
                    a.checked_mul(b.checked_add(c).unwrap()).unwrap(),
                    a.checked_mul(b)
                        .unwrap()
                        .checked_add(a.checked_mul(c).unwrap())
                        .unwrap()
                );
                assert_eq!(a.checked_add(b).unwrap(), b.checked_add(a).unwrap());
                assert_eq!(a.checked_mul(b).unwrap(), b.checked_mul(a).unwrap());
            }
        }
    }
}
#[test]
fn checked_arithmetic_and_unsupported_phases() {
    assert_eq!(
        C::integer(i128::MAX).checked_add(C::ONE),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(
        C::integer(i128::MAX).checked_mul(C::integer(2)),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(
        C::integer(i128::MIN).checked_neg(),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(
        C::new([0, 0, i128::MIN, 0], 0).conjugate(),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(
        C::ONE.checked_add(C::new([1, 0, 0, 0], 128)),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(
        C::new([1, 0, 0, 0], u32::MAX).checked_mul(C::new([1, 0, 0, 0], 1)),
        Err(Error::ArithmeticOverflow)
    );
    for (n, d, j) in [
        (0, 1, 0),
        (1, 1, 4),
        (1, 4, 1),
        (-1, 4, 7),
        (1, 2, 2),
        (3, 2, 6),
    ] {
        assert_eq!(
            C::from_phase(RationalPhase::new(n, d).unwrap()).unwrap(),
            C::omega(j)
        );
    }
    let mut g = spider(NodeKind::ZSpider, 1, 3, 0, 0);
    assert_eq!(evaluate(&g, limits()), Err(Error::UnsupportedPhase));
    g.multiply_scalar(C::ZERO).unwrap();
    assert_eq!(evaluate(&g, limits()), Err(Error::UnsupportedPhase));
    let mut g = Graph::default();
    g.multiply_scalar(C::integer(i128::MAX)).unwrap();
    assert_eq!(
        g.multiply_scalar(C::integer(3)),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(g.scalar(), C::integer(i128::MAX));
}
#[test]
fn z_x_h_and_copy_maps() {
    let z = eval(&spider(NodeKind::ZSpider, 1, 4, 1, 1));
    assert_eq!(z.data(), &[C::ONE, C::ZERO, C::ZERO, C::omega(1)]);
    assert_eq!(
        eval(&spider(NodeKind::XSpider, 1, 1, 1, 1)).data(),
        &[C::ZERO, C::ONE, C::ONE, C::ZERO]
    );
    let h = eval(&generator(NodeKind::Hadamard, None, 1, 1));
    let s = C::inv_sqrt_two();
    assert_eq!(h.data(), &[s, s, s, s.checked_neg().unwrap()]);
    let identity = eval(&generator(NodeKind::Identity, None, 1, 1));
    assert_eq!(h.compose(&h, limits()).unwrap(), identity);
    assert_eq!(
        eval(&spider(NodeKind::ZSpider, 0, 1, 1, 2)).data(),
        &[
            C::ONE,
            C::ZERO,
            C::ZERO,
            C::ZERO,
            C::ZERO,
            C::ZERO,
            C::ZERO,
            C::ONE
        ]
    );
    assert_eq!(
        eval(&spider(NodeKind::XSpider, 0, 1, 1, 2)).data(),
        &[s, C::ZERO, C::ZERO, s, C::ZERO, s, s, C::ZERO]
    );
    // Definition X = H^(outputs) Z H^(inputs), for every small arity and T phase.
    let unit = expected(0, 0, vec![C::ONE]);
    for inputs in 0..=2 {
        for outputs in 0..=2 {
            let mut hi = unit.clone();
            let mut ho = unit.clone();
            for _ in 0..inputs {
                hi = hi.tensor(&h, limits()).unwrap();
            }
            for _ in 0..outputs {
                ho = ho.tensor(&h, limits()).unwrap();
            }
            let z = eval(&spider(NodeKind::ZSpider, 1, 4, inputs, outputs));
            assert_eq!(
                eval(&spider(NodeKind::XSpider, 1, 4, inputs, outputs)),
                ho.compose(&z, limits())
                    .unwrap()
                    .compose(&hi, limits())
                    .unwrap()
            );
        }
    }
}
#[test]
fn bell_ghz_nullary_scalars_and_closed_loops() {
    let cup = eval(&spider(NodeKind::ZSpider, 0, 1, 0, 2));
    let cap = eval(&spider(NodeKind::ZSpider, 0, 1, 2, 0));
    assert_eq!(cup.data(), &[C::ONE, C::ZERO, C::ZERO, C::ONE]);
    assert_eq!(
        cap.compose(&cup, limits()).unwrap().data(),
        &[C::integer(2)]
    );
    for kind in [NodeKind::ZSpider, NodeKind::XSpider] {
        assert_eq!(eval(&spider(kind, 0, 1, 0, 0)).data(), &[C::integer(2)]);
        assert_eq!(eval(&spider(kind, 1, 1, 0, 0)).data(), &[C::ZERO]);
    }
    assert_eq!(
        eval(&spider(NodeKind::ZSpider, 0, 1, 0, 3)).data(),
        &[
            C::ONE,
            C::ZERO,
            C::ZERO,
            C::ZERO,
            C::ZERO,
            C::ZERO,
            C::ZERO,
            C::ONE
        ]
    );
    let mut g = generator(NodeKind::Identity, None, 0, 0);
    let v = g.nodes().next().unwrap().0;
    g.add_edge(v, v, EdgeKind::Plain).unwrap();
    assert_eq!(eval(&g).data(), &[C::integer(2)]);
    g.multiply_scalar(C::omega(1)).unwrap();
    assert_eq!(
        eval(&g).data(),
        &[C::omega(1).checked_mul(C::integer(2)).unwrap()]
    );
    assert_eq!(eval(&Graph::default()).data(), &[C::ONE]);
}
#[test]
fn boundary_order_and_kronecker_product() {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let mut b = vec![];
    for _ in 0..4 {
        b.push(g.add_node(NodeKind::Boundary, p, None).unwrap());
    }
    g.add_edge(b[0], b[2], EdgeKind::Plain).unwrap();
    g.add_edge(b[1], b[3], EdgeKind::Plain).unwrap();
    g.set_boundaries(vec![b[0], b[1]], vec![b[2], b[3]])
        .unwrap();
    let id = eval(&generator(NodeKind::Identity, None, 1, 1));
    assert_eq!(eval(&g), id.tensor(&id, limits()).unwrap());
    g.set_boundaries(vec![b[0], b[1]], vec![b[3], b[2]])
        .unwrap();
    let swap = eval(&g);
    assert_eq!(swap.get(2, 1), Some(C::ONE));
    assert_eq!(swap.get(1, 1), Some(C::ZERO));
    assert_eq!(
        swap.compose(&swap, limits()).unwrap(),
        id.tensor(&id, limits()).unwrap()
    );
    g.set_boundaries(vec![b[1], b[0]], vec![b[3], b[2]])
        .unwrap();
    assert_eq!(eval(&g), id.tensor(&id, limits()).unwrap());
    assert_eq!(swap.get(4, 0), None);
    let z = eval(&spider(NodeKind::ZSpider, 1, 1, 1, 1));
    let x = eval(&spider(NodeKind::XSpider, 1, 1, 1, 1));
    assert_ne!(
        z.tensor(&x, limits()).unwrap(),
        x.tensor(&z, limits()).unwrap()
    );
}
#[test]
fn multiedges_self_loops_hadamard_edges_and_transport() {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let a = g
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let b = g
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    g.add_edge(a, b, EdgeKind::Plain).unwrap();
    g.add_edge(a, b, EdgeKind::Plain).unwrap();
    assert_eq!(eval(&g).data(), &[C::integer(2)]);
    g.add_edge(a, a, EdgeKind::Plain).unwrap();
    assert_eq!(eval(&g).data(), &[C::integer(2)]);
    let mut wire = Graph::default();
    let p = wire.space().standard_site().unwrap();
    let a = wire.add_node(NodeKind::Boundary, p, None).unwrap();
    let b = wire.add_node(NodeKind::Boundary, p, None).unwrap();
    let e = wire.add_edge(a, b, EdgeKind::Hadamard).unwrap();
    wire.set_boundaries(vec![a], vec![b]).unwrap();
    assert_eq!(
        eval(&wire),
        eval(&generator(NodeKind::Hadamard, None, 1, 1))
    );
    wire.remove_edge(e).unwrap();
    wire.add_edge(a, b, EdgeKind::Transport).unwrap();
    assert_eq!(
        eval(&wire),
        eval(&generator(NodeKind::Identity, None, 1, 1))
    );
    let mut h_loop = generator(NodeKind::Hadamard, None, 0, 0);
    let h = h_loop.nodes().next().unwrap().0;
    h_loop.add_edge(h, h, EdgeKind::Plain).unwrap();
    assert_eq!(eval(&h_loop).data(), &[C::ZERO]);
}
#[test]
fn evaluator_and_matrix_limits_are_explicit() {
    let h = generator(NodeKind::Hadamard, None, 1, 1);
    assert_eq!(
        evaluate(
            &h,
            EvaluationLimits {
                max_edges: 0,
                ..limits()
            }
        ),
        Err(Error::EvaluationLimit(Some("max_edges")))
    );
    assert_eq!(
        evaluate(
            &h,
            EvaluationLimits {
                max_entries: 1,
                ..limits()
            }
        ),
        Err(Error::EvaluationLimit(Some("max_entries")))
    );
    assert_eq!(
        evaluate(
            &h,
            EvaluationLimits {
                max_work: 0,
                ..limits()
            }
        ),
        Err(Error::EvaluationLimit(Some("max_work")))
    );
    assert_eq!(
        Matrix::new(usize::MAX, 1, vec![], limits()),
        Err(Error::EvaluationLimit(None))
    );
    assert_eq!(
        Matrix::new(1, 1, vec![], limits()),
        Err(Error::ShapeMismatch)
    );
    let h = eval(&h);
    let cup = eval(&spider(NodeKind::ZSpider, 0, 1, 0, 2));
    assert_eq!(h.compose(&cup, limits()), Err(Error::ShapeMismatch));
    assert_eq!(
        h.compose(
            &h,
            EvaluationLimits {
                max_work: 0,
                ..limits()
            }
        ),
        Err(Error::EvaluationLimit(Some("max_work")))
    );
    assert_eq!(
        h.tensor(
            &h,
            EvaluationLimits {
                max_entries: 1,
                ..limits()
            }
        ),
        Err(Error::EvaluationLimit(Some("max_entries")))
    );
    assert_eq!(
        h.tensor(
            &h,
            EvaluationLimits {
                max_work: 0,
                ..limits()
            }
        ),
        Err(Error::EvaluationLimit(Some("max_work")))
    );
}

#[test]
fn cnot_includes_the_required_scalar() {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let z = g
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let x = g
        .add_node(NodeKind::XSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    g.add_edge(z, x, EdgeKind::Plain).unwrap();
    let mut b = vec![];
    for v in [z, x, z, x] {
        let id = g.add_node(NodeKind::Boundary, p, None).unwrap();
        g.add_edge(id, v, EdgeKind::Plain).unwrap();
        b.push(id);
    }
    g.set_boundaries(b[..2].to_vec(), b[2..].to_vec()).unwrap();
    let unnormalized = eval(&g);
    g.multiply_scalar(C::new([0, 1, 0, -1], 0)).unwrap(); // sqrt(2), not 1/sqrt(2)
    let cnot = eval(&g);
    for column in 0..4 {
        for row in 0..4 {
            let expected_row = column ^ ((column >> 1) & 1);
            assert_eq!(
                cnot.get(row, column),
                Some(if row == expected_row { C::ONE } else { C::ZERO })
            );
            assert_eq!(
                unnormalized.get(row, column),
                Some(if row == expected_row {
                    C::inv_sqrt_two()
                } else {
                    C::ZERO
                })
            );
        }
    }
}
#[test]
fn graph_contraction_agrees_with_sequential_and_parallel_maps() {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let a = g.add_node(NodeKind::Hadamard, p, None).unwrap();
    let b = g.add_node(NodeKind::Hadamard, p, None).unwrap();
    let i = g.add_node(NodeKind::Boundary, p, None).unwrap();
    let o = g.add_node(NodeKind::Boundary, p, None).unwrap();
    g.add_edge(i, a, EdgeKind::Plain).unwrap();
    g.add_edge(a, b, EdgeKind::Plain).unwrap();
    g.add_edge(b, o, EdgeKind::Plain).unwrap();
    g.set_boundaries(vec![i], vec![o]).unwrap();
    let h = eval(&generator(NodeKind::Hadamard, None, 1, 1));
    assert_eq!(eval(&g), h.compose(&h, limits()).unwrap());
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let mut inputs = vec![];
    let mut outputs = vec![];
    for kind in [NodeKind::ZSpider, NodeKind::XSpider] {
        let v = g
            .add_node(kind, p, Some(RationalPhase::new(1, 1).unwrap()))
            .unwrap();
        let i = g.add_node(NodeKind::Boundary, p, None).unwrap();
        let o = g.add_node(NodeKind::Boundary, p, None).unwrap();
        g.add_edge(i, v, EdgeKind::Plain).unwrap();
        g.add_edge(v, o, EdgeKind::Plain).unwrap();
        inputs.push(i);
        outputs.push(o);
    }
    g.set_boundaries(inputs, outputs).unwrap();
    let z = eval(&spider(NodeKind::ZSpider, 1, 1, 1, 1));
    let x = eval(&spider(NodeKind::XSpider, 1, 1, 1, 1));
    assert_eq!(eval(&g), z.tensor(&x, limits()).unwrap());
}
