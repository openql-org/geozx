// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

use super::*;
use crate::Point;

fn spatial() -> (Graph, NodeId, NodeId) {
    let mut space = EuclideanSpace::new(1);
    let p = space.add_site(Point::new(vec![0.]).unwrap()).unwrap();
    let q = space.add_site(Point::new(vec![1.]).unwrap()).unwrap();
    let mut graph = Graph::new(space);
    let a = graph
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let b = graph
        .add_node(NodeKind::ZSpider, q, Some(RationalPhase::ZERO))
        .unwrap();
    (graph, a, b)
}
#[test]
fn exhausted_graph_ids_fail_atomically() {
    let mut graph = Graph::default();
    let p = graph.space().standard_site().unwrap();
    let a = graph
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    graph.next_node = u64::MAX;
    let before = graph.clone();
    assert_eq!(
        graph.add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO)),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(graph, before);
    graph.next_edge = u64::MAX;
    let before = graph.clone();
    assert_eq!(
        graph.add_edge(a, a, EdgeKind::Plain),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(graph, before);
}
#[test]
fn validate_rejects_nonlocal_and_dangling_edges() {
    let (mut graph, a, b) = spatial();
    let edge = graph.add_edge(a, b, EdgeKind::Transport).unwrap();
    graph.edges.get_mut(&edge).unwrap().kind = EdgeKind::Plain;
    assert_eq!(graph.validate(), Err(Error::NonLocalEdge));
    graph.edges.get_mut(&edge).unwrap().kind = EdgeKind::Transport;
    for end in 0..2 {
        let mut invalid = graph.clone();
        invalid.edges.get_mut(&edge).unwrap().endpoints[end] = NodeId(u64::MAX);
        assert_eq!(invalid.validate(), Err(Error::UnknownNode));
    }
}
#[test]
fn validate_rejects_missing_sites_invalid_phases_and_invalid_space() {
    let mut graph = Graph::default();
    let p = graph.space().standard_site().unwrap();
    let a = graph
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    graph.nodes.get_mut(&a).unwrap().site = SiteId(u64::MAX);
    assert_eq!(graph.validate(), Err(Error::UnknownSite));
    graph.nodes.get_mut(&a).unwrap().site = p;
    graph.nodes.get_mut(&a).unwrap().phase = None;
    assert_eq!(graph.validate(), Err(Error::InvalidPhase));
    graph.nodes.get_mut(&a).unwrap().phase = Some(RationalPhase::ZERO);
    graph.space = EuclideanSpace::new(1);
    assert_eq!(graph.validate(), Err(Error::UnknownSite));
    // Replace the valid point with a mismatched-dimensional point through a test-only constructor.
    graph.space = crate::space::tests::invalid_space();
    assert_eq!(
        graph.validate(),
        Err(Error::DimensionMismatch {
            expected: 1,
            actual: 0
        })
    );
}
#[test]
fn internal_phase_updates_validate_the_node_kind() {
    let mut graph = Graph::default();
    let p = graph.space().standard_site().unwrap();
    let a = graph.add_node(NodeKind::Identity, p, None).unwrap();
    let before = graph.clone();
    assert_eq!(
        graph.set_phase(a, RationalPhase::ZERO),
        Err(Error::InvalidPhase)
    );
    assert_eq!(
        graph.set_phase(NodeId(u64::MAX), RationalPhase::ZERO),
        Err(Error::UnknownNode)
    );
    assert_eq!(graph, before);
}
#[test]
fn rewiring_checks_sites_and_preserves_state_on_failure() {
    let (mut graph, a, b) = spatial();
    let edge = graph.add_edge(a, a, EdgeKind::Plain).unwrap();
    let before = graph.clone();
    assert_eq!(
        graph.reconnect(Port { edge, end: 0 }, b),
        Err(Error::NonLocalEdge)
    );
    assert_eq!(graph, before);
    assert_eq!(
        graph.reconnect(
            Port {
                edge: EdgeId(u64::MAX),
                end: 0
            },
            a
        ),
        Err(Error::UnknownEdge)
    );
    assert_eq!(
        graph.reconnect(Port { edge, end: 0 }, NodeId(u64::MAX)),
        Err(Error::UnknownNode)
    );
    graph.edges.get_mut(&edge).unwrap().endpoints[1] = NodeId(u64::MAX);
    assert_eq!(
        graph.reconnect(Port { edge, end: 0 }, a),
        Err(Error::UnknownNode)
    );
}

#[test]
fn internal_updates_succeed_after_rejected_changes() {
    let (mut graph, a, b) = spatial();
    graph
        .set_phase(a, RationalPhase::new(1, 4).unwrap())
        .unwrap();
    assert_eq!(
        graph.node(a).unwrap().phase,
        Some(RationalPhase::new(1, 4).unwrap())
    );
    let e = graph.add_edge(a, b, EdgeKind::Transport).unwrap();
    graph.reconnect(Port { edge: e, end: 1 }, a).unwrap();
    assert_eq!(graph.edge(e).unwrap().endpoints, [a, a]);
    graph.validate().unwrap();
}

#[test]
fn edge_kind_changes_cannot_create_an_implicit_nonlocal_wire() {
    let (mut graph, a, b) = spatial();
    let edge = graph.add_edge(a, b, EdgeKind::Transport).unwrap();
    let before = graph.clone();
    assert_eq!(
        graph.set_edge_kind(edge, EdgeKind::Plain),
        Err(Error::NonLocalEdge)
    );
    assert_eq!(graph, before);
    assert_eq!(
        graph.set_edge_kind(EdgeId(u64::MAX), EdgeKind::Plain),
        Err(Error::UnknownEdge)
    );
    graph.set_edge_kind(edge, EdgeKind::Transport).unwrap();
    graph.reconnect(Port { edge, end: 1 }, a).unwrap();
    graph.set_edge_kind(edge, EdgeKind::Plain).unwrap();
    assert_eq!(graph.edge(edge).unwrap().kind, EdgeKind::Plain);
}

#[test]
fn composition_edge_id_exhaustion_is_reported_without_touching_inputs() {
    let left = Graph {
        next_edge: u64::MAX,
        ..Graph::default()
    };
    let mut right = Graph::default();
    let p = right.space().standard_site().unwrap();
    let a = right
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let b = right
        .add_node(NodeKind::XSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    right.add_edge(a, b, EdgeKind::Plain).unwrap();
    let before = (left.clone(), right.clone());
    assert_eq!(left.tensor(&right), Err(Error::ArithmeticOverflow));
    assert_eq!(left.compose(&right), Err(Error::ArithmeticOverflow));
    assert_eq!((left, right), before);
}

#[test]
fn importing_into_a_composition_result_completes_after_successful_allocation() {
    let mut right = Graph::default();
    let p = right.space().standard_site().unwrap();
    let a = right
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    right.add_edge(a, a, EdgeKind::Plain).unwrap();
    right.multiply_scalar(Cyclotomic8::integer(2)).unwrap();
    let mut left = Graph::default();
    let mapping = left.import_graph(&right).unwrap();
    assert_eq!(mapping.len(), 1);
    assert_eq!(left.scalar(), Cyclotomic8::integer(2));
    assert_eq!(left.edges().count(), 1);
    left.validate().unwrap();
}

#[test]
fn quantitative_sequence_rolls_back_a_successful_step_when_later_allocation_fails() {
    use crate::quantitative::{NumericalPolicy, simplify_nonincreasing};
    use crate::rewrite::{RuleId, StopReason};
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
        .add_node(
            NodeKind::ZSpider,
            p,
            Some(RationalPhase::new(7, 4).unwrap()),
        )
        .unwrap();
    let i = graph.add_node(NodeKind::Boundary, p, None).unwrap();
    let o = graph.add_node(NodeKind::Boundary, p, None).unwrap();
    graph.add_edge(i, a, EdgeKind::Plain).unwrap();
    graph.add_edge(a, b, EdgeKind::Plain).unwrap();
    graph.add_edge(b, o, EdgeKind::Plain).unwrap();
    graph.set_boundaries(vec![i], vec![o]).unwrap();
    graph.next_edge = u64::MAX;
    let before = graph.clone();
    let mut one_step = graph.clone();
    let report = simplify_nonincreasing(
        &mut one_step,
        &RuleId::ALL,
        1,
        crate::EvaluationLimits::default(),
        NumericalPolicy::default(),
    )
    .unwrap();
    assert_eq!(report.steps.len(), 1);
    assert_eq!(report.stop, StopReason::StepLimit);
    assert_ne!(one_step, before);
    assert_eq!(
        simplify_nonincreasing(
            &mut graph,
            &RuleId::ALL,
            10,
            crate::EvaluationLimits::default(),
            NumericalPolicy::default()
        ),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(graph, before);
}

#[test]
fn flipping_spiders_preserves_their_phase_and_rejects_other_node_kinds() {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let h = g.add_node(NodeKind::Hadamard, p, None).unwrap();
    let before = g.clone();
    assert_eq!(g.flip_spider(h), Err(Error::InvalidPhase));
    assert_eq!(g, before);
    assert_eq!(g.flip_spider(NodeId(u64::MAX)), Err(Error::UnknownNode));
}

#[test]
fn compact_gate_and_movement_preflight_failures_are_atomic() {
    use crate::circuit::{Circuit, Gate};
    let space = Graph::default().space().clone();
    let p = space.standard_site().unwrap();
    let source = Circuit::new(space, vec![p; 2]).unwrap().into_graph();
    let ports: Vec<_> = source
        .outputs()
        .iter()
        .map(|&id| source.ports(id).unwrap()[0])
        .collect();
    let plan = Gate::Cnot {
        control: 0,
        target: 1,
    }
    .plan(&[p, p])
    .unwrap();
    for (node, edge) in [(u64::MAX, 0), (0, u64::MAX)] {
        let mut g = source.clone();
        g.next_node = node;
        g.next_edge = edge;
        let before = g.clone();
        let mut cached = ports.clone();
        assert_eq!(
            g.append_gate(&plan, &mut cached),
            Err(Error::ArithmeticOverflow)
        );
        assert_eq!(g, before);
        assert_eq!(cached, ports);
        assert_eq!(g.transport_output(0, p), Err(Error::ArithmeticOverflow));
        assert_eq!(g, before);
    }
    let mut g = source.clone();
    g.scalar = Cyclotomic8::new([0, i128::MAX, 0, -i128::MAX], 0);
    let before = g.clone();
    let mut cached = ports.clone();
    g.append_gate(&plan, &mut cached).unwrap();
    assert_eq!(g.factor().sqrt2_power, 1);
    assert_eq!(g.scalar(), before.scalar());
    g.validate().unwrap();
    let mut g = source;
    let before = g.clone();
    let mut cached = ports;
    cached[0].edge = EdgeId(u64::MAX);
    let old = cached.clone();
    assert_eq!(g.append_gate(&plan, &mut cached), Err(Error::UnknownEdge));
    assert_eq!(g, before);
    assert_eq!(cached, old);
}

#[test]
fn interface_placement_and_relocation_preflight_preserve_graphs_on_error() {
    let p = Graph::default().space().standard_site().unwrap();
    let mut g = Graph::default();
    let a = g.add_node(NodeKind::Boundary, p, None).unwrap();
    let b = g.add_node(NodeKind::Boundary, p, None).unwrap();
    g.add_edge(a, b, EdgeKind::Hadamard).unwrap();
    g.set_boundaries(vec![a], vec![b]).unwrap();
    let before = g.clone();
    assert_eq!(
        g.place_interfaces(&[], &[p]),
        Err(Error::BoundaryTypeMismatch)
    );
    assert_eq!(
        g.place_interfaces(&[p], &[p]),
        Err(Error::ExpectedOrdinaryZx)
    );
    assert_eq!(g.relocate_node(a, p), Err(Error::InvalidGraphRewrite));
    assert_eq!(g, before);
}

#[test]
fn deferred_kernel_factors_and_valid_relocation_preserve_the_complete_map() {
    let mut graph = Graph::default();
    graph
        .multiply_factor(crate::GlobalFactor {
            sqrt2_power: 1000,
            phase: RationalPhase::ZERO,
        })
        .unwrap();
    assert_eq!(graph.factor().sqrt2_power, 1000);
    graph
        .multiply_factor(crate::GlobalFactor {
            sqrt2_power: -1000,
            phase: RationalPhase::ZERO,
        })
        .unwrap();
    assert_eq!(graph.scalar(), Cyclotomic8::ONE);
    assert_eq!(graph.factor(), crate::GlobalFactor::ONE);
    let mut space = EuclideanSpace::new(1);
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
    graph.relocate_node(z, a).unwrap();
    graph.place_interfaces(&[], &[a]).unwrap();
    assert_eq!(
        crate::evaluate(&graph, Default::default()).unwrap(),
        expected
    );
    assert_eq!(graph.node(z).unwrap().site, a);
}

#[test]
fn successful_composition_maps_each_ordered_interface_in_kernel_tests() {
    let space = EuclideanSpace::new(0);
    let p = space.standard_site().unwrap();
    let a = crate::circuit::Circuit::new(space.clone(), vec![p])
        .unwrap()
        .into_graph();
    let b = a.clone();
    let limits = crate::EvaluationLimits::default();
    let matrix = crate::evaluate(&a, limits).unwrap();
    assert_eq!(
        crate::evaluate(&a.tensor(&b).unwrap(), limits).unwrap(),
        matrix.tensor(&matrix, limits).unwrap()
    );
    assert_eq!(
        crate::evaluate(&a.compose(&b).unwrap(), limits).unwrap(),
        matrix.compose(&matrix, limits).unwrap()
    );
    assert_eq!(a.embed_at(space, p).unwrap(), a);
}

#[test]
fn interface_placement_updates_both_boundary_directions_and_keeps_internal_edges() {
    let mut space = EuclideanSpace::new(1);
    let a = space
        .add_site(crate::Point::new(vec![0.]).unwrap())
        .unwrap();
    let b = space
        .add_site(crate::Point::new(vec![1.]).unwrap())
        .unwrap();
    let mut g = Graph::new(space);
    let input = g.add_node(NodeKind::Boundary, a, None).unwrap();
    let z = g
        .add_node(NodeKind::ZSpider, a, Some(RationalPhase::ZERO))
        .unwrap();
    let w = g
        .add_node(NodeKind::ZSpider, a, Some(RationalPhase::ZERO))
        .unwrap();
    let output = g.add_node(NodeKind::Boundary, a, None).unwrap();
    let incoming = g.add_edge(input, z, EdgeKind::Plain).unwrap();
    let internal = g.add_edge(z, w, EdgeKind::Plain).unwrap();
    let outgoing = g.add_edge(w, output, EdgeKind::Plain).unwrap();
    g.set_boundaries(vec![input], vec![output]).unwrap();
    let expected = crate::evaluate(&g, Default::default()).unwrap();
    g.place_interfaces(&[b], &[b]).unwrap();
    assert_eq!(g.edge(incoming).unwrap().kind, EdgeKind::Transport);
    assert_eq!(g.edge(outgoing).unwrap().kind, EdgeKind::Transport);
    assert_eq!(g.edge(internal).unwrap().kind, EdgeKind::Plain);
    assert_eq!(crate::evaluate(&g, Default::default()).unwrap(), expected);
    g.validate().unwrap();
}
