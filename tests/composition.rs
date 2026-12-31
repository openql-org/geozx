// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

use geozx::*;

fn limits() -> EvaluationLimits {
    EvaluationLimits {
        max_work: 50_000_000,
        ..EvaluationLimits::default()
    }
}
fn eval(graph: &Graph) -> Matrix {
    evaluate(graph, limits()).unwrap()
}
fn wire(space: &EuclideanSpace, a: SiteId, b: SiteId, kind: EdgeKind) -> Graph {
    let mut graph = Graph::new(space.clone());
    let input = graph.add_node(NodeKind::Boundary, a, None).unwrap();
    let output = graph.add_node(NodeKind::Boundary, b, None).unwrap();
    graph.add_edge(input, output, kind).unwrap();
    graph.set_boundaries(vec![input], vec![output]).unwrap();
    graph
}
fn sites() -> (EuclideanSpace, Vec<SiteId>) {
    let mut space = EuclideanSpace::new(1);
    let mut sites = vec![];
    for x in [0., 1., 3.] {
        sites.push(space.add_site(Point::new(vec![x]).unwrap()).unwrap());
    }
    (space, sites)
}
#[test]
fn serial_composition_retains_transport_generators_and_adds_costs() {
    let (space, s) = sites();
    let before = wire(&space, s[0], s[1], EdgeKind::Transport);
    let after = wire(&space, s[1], s[2], EdgeKind::Transport);
    let originals = (before.clone(), after.clone());
    let joined = after.compose(&before).unwrap();
    assert_eq!(joined.nodes().count(), 4);
    assert_eq!(joined.edges().count(), 3);
    assert_eq!(
        joined
            .nodes()
            .filter(|(_, n)| n.kind == NodeKind::Identity)
            .count(),
        2
    );
    assert_eq!(wire_cost(&joined).unwrap().transport_count, 2);
    assert_eq!(
        wire_cost(&joined).unwrap().value,
        wire_cost(&before).unwrap().value + wire_cost(&after).unwrap().value
    );
    assert_eq!(
        eval(&joined),
        eval(&after).compose(&eval(&before), limits()).unwrap()
    );
    assert_eq!((before, after), originals);
}
#[test]
fn parallel_composition_preserves_site_layout_and_boundary_order() {
    let (space, s) = sites();
    let mut left = wire(&space, s[0], s[1], EdgeKind::Transport);
    let mut right = wire(&space, s[2], s[2], EdgeKind::Hadamard);
    let left_id = left.inputs()[0];
    left.set_layout(left_id, Some(LayoutPoint::new(7., 8.).unwrap()))
        .unwrap();
    let right_id = right.outputs()[0];
    right
        .set_layout(right_id, Some(LayoutPoint::new(9., 10.).unwrap()))
        .unwrap();
    left.multiply_scalar(Cyclotomic8::omega(1)).unwrap();
    right.multiply_scalar(Cyclotomic8::integer(2)).unwrap();
    let joined = left.tensor(&right).unwrap();
    assert_eq!(joined.space(), &space);
    assert_eq!(
        joined.node(left_id).unwrap().layout,
        left.node(left_id).unwrap().layout
    );
    assert_eq!(
        joined.node(joined.outputs()[1]).unwrap().layout,
        right.node(right_id).unwrap().layout
    );
    assert_eq!(
        joined
            .inputs()
            .iter()
            .map(|&id| joined.node(id).unwrap().site)
            .collect::<Vec<_>>(),
        vec![s[0], s[2]]
    );
    assert_eq!(
        joined
            .outputs()
            .iter()
            .map(|&id| joined.node(id).unwrap().site)
            .collect::<Vec<_>>(),
        vec![s[1], s[2]]
    );
    assert!(joined.inputs()[1].index() > left.nodes().map(|(id, _)| id.index()).max().unwrap());
    assert_eq!(
        wire_cost(&joined).unwrap().value,
        wire_cost(&left).unwrap().value + wire_cost(&right).unwrap().value
    );
    assert_eq!(
        eval(&joined),
        eval(&left).tensor(&eval(&right), limits()).unwrap()
    );
}
#[test]
fn sequential_matrix_order_is_self_after_rhs_and_scalars_are_exact() {
    let space = EuclideanSpace::new(0);
    let p = space.standard_site().unwrap();
    let h = wire(&space, p, p, EdgeKind::Hadamard);
    let mut z = Graph::default();
    let input = z.add_node(NodeKind::Boundary, p, None).unwrap();
    let spider = z
        .add_node(
            NodeKind::ZSpider,
            p,
            Some(RationalPhase::new(1, 4).unwrap()),
        )
        .unwrap();
    let output = z.add_node(NodeKind::Boundary, p, None).unwrap();
    z.add_edge(input, spider, EdgeKind::Plain).unwrap();
    z.add_edge(spider, output, EdgeKind::Plain).unwrap();
    z.set_boundaries(vec![input], vec![output]).unwrap();
    z.multiply_scalar(Cyclotomic8::omega(3)).unwrap();
    assert_eq!(
        eval(&h.compose(&z).unwrap()),
        eval(&h).compose(&eval(&z), limits()).unwrap()
    );
    assert_ne!(eval(&h.compose(&z).unwrap()), eval(&z.compose(&h).unwrap()));
    assert_eq!(h.compose(&z).unwrap().scalar(), Cyclotomic8::omega(3));
}
#[test]
fn cup_cap_composition_keeps_closed_scalar_and_ordered_interfaces() {
    let mut cup = Graph::default();
    let p = cup.space().standard_site().unwrap();
    let z = cup
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let mut ends = vec![];
    for _ in 0..2 {
        let b = cup.add_node(NodeKind::Boundary, p, None).unwrap();
        cup.add_edge(z, b, EdgeKind::Plain).unwrap();
        ends.push(b);
    }
    cup.set_boundaries(vec![], ends.clone()).unwrap();
    let mut cap = cup.clone();
    cap.set_boundaries(ends, vec![]).unwrap();
    let closed = cap.compose(&cup).unwrap();
    assert!(closed.inputs().is_empty());
    assert!(closed.outputs().is_empty());
    assert_eq!(eval(&closed).data(), &[Cyclotomic8::integer(2)]);
}
#[test]
fn composition_does_not_drop_parallel_edges_or_self_loops() {
    let mut graph = Graph::default();
    let p = graph.space().standard_site().unwrap();
    let a = graph
        .add_node(
            NodeKind::ZSpider,
            p,
            Some(RationalPhase::new(1, 4).unwrap()),
        )
        .unwrap();
    let b = graph
        .add_node(NodeKind::XSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    graph.add_edge(a, b, EdgeKind::Plain).unwrap();
    graph.add_edge(a, b, EdgeKind::Hadamard).unwrap();
    graph.add_edge(a, a, EdgeKind::Plain).unwrap();
    let joined = graph.tensor(&graph).unwrap();
    assert_eq!(joined.edges().count(), 6);
    assert_eq!(
        joined
            .edges()
            .filter(|(_, e)| e.endpoints[0] == e.endpoints[1])
            .count(),
        2
    );
    assert_eq!(
        eval(&joined),
        eval(&graph).tensor(&eval(&graph), limits()).unwrap()
    );
    let scalar = Graph::default();
    assert_eq!(eval(&scalar.compose(&graph).unwrap()), eval(&graph));
}
#[test]
fn composition_rejects_space_arity_and_ordered_site_mismatches() {
    let (space, s) = sites();
    let left = wire(&space, s[0], s[1], EdgeKind::Transport);
    let right = wire(&space, s[2], s[2], EdgeKind::Plain);
    assert_eq!(left.compose(&right), Err(Error::BoundaryTypeMismatch));
    assert_eq!(
        left.compose(&Graph::new(space.clone())),
        Err(Error::BoundaryTypeMismatch)
    );
    let mut other = space.clone();
    other.add_site(Point::new(vec![9.]).unwrap()).unwrap();
    let other = wire(&other, s[0], s[1], EdgeKind::Transport);
    assert_eq!(left.tensor(&other), Err(Error::SpaceMismatch));
    assert_eq!(left.compose(&other), Err(Error::SpaceMismatch));
    let mut invalid = Graph::new(space);
    invalid.add_node(NodeKind::Identity, s[0], None).unwrap();
    assert_eq!(
        left.tensor(&invalid),
        Err(Error::InvalidArity {
            expected: 2,
            actual: 0
        })
    );
    assert_eq!(
        invalid.compose(&right),
        Err(Error::InvalidArity {
            expected: 2,
            actual: 0
        })
    );
}
#[test]
fn composition_overflow_leaves_inputs_unchanged() {
    let mut a = Graph::default();
    let mut b = Graph::default();
    a.multiply_scalar(Cyclotomic8::integer(i128::MAX)).unwrap();
    b.multiply_scalar(Cyclotomic8::integer(3)).unwrap();
    let before = (a.clone(), b.clone());
    assert_eq!(a.tensor(&b), Err(Error::ArithmeticOverflow));
    assert_eq!(a.compose(&b), Err(Error::ArithmeticOverflow));
    assert_eq!((a, b), before);
}
#[test]
fn compositions_are_semantically_associative_and_interchange_preserves_order() {
    let space = EuclideanSpace::new(0);
    let p = space.standard_site().unwrap();
    let h = wire(&space, p, p, EdgeKind::Hadamard);
    let id = wire(&space, p, p, EdgeKind::Plain);
    assert_eq!(
        eval(&h.compose(&id).unwrap().compose(&h).unwrap()),
        eval(&h.compose(&id.compose(&h).unwrap()).unwrap())
    );
    let lhs = h
        .tensor(&id)
        .unwrap()
        .compose(&id.tensor(&h).unwrap())
        .unwrap();
    let rhs = h
        .compose(&id)
        .unwrap()
        .tensor(&id.compose(&h).unwrap())
        .unwrap();
    // The unsimplified graph has more legs; choose an explicit reference budget.
    assert_eq!(eval(&lhs), eval(&rhs));
}
