// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{
    Cyclotomic8 as C, RationalPhase as P,
    graph_gadget::*,
    graphlike::GraphLike,
    rewrite::{SemanticVerification, StopReason, Verification},
    *,
};
fn z(g: &mut Graph, phase: P) -> NodeId {
    g.add_node(
        NodeKind::ZSpider,
        g.space().standard_site().unwrap(),
        Some(phase),
    )
    .unwrap()
}
fn boundary(g: &mut Graph, node: NodeId) -> NodeId {
    let b = g
        .add_node(NodeKind::Boundary, g.space().standard_site().unwrap(), None)
        .unwrap();
    g.add_edge(b, node, EdgeKind::Plain).unwrap();
    b
}
fn fixture(
    k: usize,
    phases: &[P],
    mask: usize,
    axel_phase: P,
) -> (GraphLike, Vec<NodeId>, Vec<(NodeId, NodeId)>) {
    let mut g = Graph::default();
    let mut support = vec![];
    let mut outputs = vec![];
    for i in 0..k {
        let v = z(&mut g, P::new(i as i128, 4).unwrap());
        outputs.push(boundary(&mut g, v));
        support.push(v);
    }
    let mut bit = 0;
    for i in 0..k {
        for j in i + 1..k {
            if mask & (1 << bit) != 0 {
                g.add_edge(support[i], support[j], EdgeKind::Hadamard)
                    .unwrap();
            }
            bit += 1;
        }
    }
    let mut gadgets = vec![];
    for &phase in phases {
        let axel = z(&mut g, axel_phase);
        let leaf = z(&mut g, phase);
        g.add_edge(leaf, axel, EdgeKind::Hadamard).unwrap();
        for &v in &support {
            g.add_edge(v, axel, EdgeKind::Hadamard).unwrap();
        }
        gadgets.push((axel, leaf));
    }
    g.set_boundaries(vec![], outputs).unwrap();
    (GraphLike::new(g).unwrap(), support, gadgets)
}
fn symbolic() -> GraphGadgetOptions {
    GraphGadgetOptions {
        verification: Verification::NotRequested,
        ..GraphGadgetOptions::default()
    }
}
fn limits() -> EvaluationLimits {
    EvaluationLimits {
        max_edges: 2048,
        max_entries: 16384,
        max_work: 20_000_000,
    }
}
fn sqrt_power(power: i128) -> C {
    let mut result = C::ONE;
    for _ in 0..power.unsigned_abs() {
        result = result
            .checked_mul(if power < 0 {
                C::inv_sqrt_two()
            } else {
                C::new([0, 1, 0, -1], 0)
            })
            .unwrap();
    }
    result
}
#[test]
fn fusion_matches_independently_derived_parity_tensors_on_every_small_neighborhood() {
    for k in 1usize..=3 {
        for mask in 0usize..1 << (k * (k - 1) / 2) {
            for alpha in 1..8 {
                for beta in 1..8 {
                    let phases = [P::new(alpha, 4).unwrap(), P::new(beta, 4).unwrap()];
                    let (mut graph, support, _) = fixture(k, &phases, mask, P::ZERO);
                    let mut raw = graph.into_graph();
                    raw.multiply_scalar(C::omega(3).checked_mul(C::integer(3)).unwrap())
                        .unwrap();
                    graph = GraphLike::new(raw).unwrap();
                    let before = graph.clone();
                    let report = fuse_phase_gadgets(&graph, symbolic()).unwrap();
                    assert_eq!(graph, before);
                    assert_eq!(report.stop, StopReason::NoMatch);
                    assert_eq!(report.steps.len(), 1);
                    let step = &report.steps[0];
                    assert_eq!(step.support, support);
                    let phase = phases[0].checked_add(phases[1]).unwrap();
                    assert_eq!(step.phase_after, phase);
                    assert_eq!(step.phases_before, phases);
                    assert_eq!(step.removed.len(), if phase == P::ZERO { 4 } else { 2 });
                    assert_eq!(step.retained_leaf.is_none(), phase == P::ZERO);
                    assert_eq!(
                        step.scalar_after,
                        step.scalar_before
                            .checked_mul(sqrt_power(
                                (1 - k as i128) * if phase == P::ZERO { 2 } else { 1 }
                            ))
                            .unwrap()
                    );
                    let original = evaluate(graph.graph(), limits()).unwrap();
                    let fused = evaluate(report.graph.graph(), limits()).unwrap();
                    for output in 0..1usize << k {
                        let mut p = P::ZERO;
                        let mut parity = 0;
                        for i in 0..k {
                            let bit = (output >> (k - 1 - i)) & 1;
                            parity ^= bit;
                            if bit != 0 {
                                p = p.checked_add(P::new(i as i128, 4).unwrap()).unwrap();
                            }
                        }
                        if parity != 0 {
                            p = p.checked_add(phase).unwrap();
                        }
                        let mut e = 0;
                        let mut bit = 0;
                        for i in 0..k {
                            for j in i + 1..k {
                                if mask & (1 << bit) != 0 {
                                    e += 1;
                                    if output & (1 << (k - 1 - i)) != 0
                                        && output & (1 << (k - 1 - j)) != 0
                                    {
                                        p = p.checked_add(P::new(1, 1).unwrap()).unwrap();
                                    }
                                }
                                bit += 1;
                            }
                        }
                        // Summing axel a and leaf l yields sqrt(2)^(1-k)*exp(i*pi*alpha*parity).
                        let expected = sqrt_power(2 * (1 - k as i128) - e)
                            .checked_mul(C::from_phase(p).unwrap())
                            .unwrap()
                            .checked_mul(graph.graph().scalar())
                            .unwrap();
                        assert_eq!(original.get(output, 0), Some(expected));
                        assert_eq!(fused.get(output, 0), Some(expected));
                    }
                }
            }
        }
    }
}
#[test]
fn caps_distinguish_exhaustion_and_preserve_the_source() {
    let t = P::new(1, 4).unwrap();
    let (graph, _, _) = fixture(2, &[t; 3], 0, P::ZERO);
    let before = graph.clone();
    for (cap, steps, stop) in [
        (0, 0, StopReason::StepLimit),
        (1, 1, StopReason::StepLimit),
        (2, 2, StopReason::NoMatch),
        (3, 2, StopReason::NoMatch),
    ] {
        let report = fuse_phase_gadgets(
            &graph,
            GraphGadgetOptions {
                max_steps: cap,
                verification: Verification::Exact(limits()),
                ..GraphGadgetOptions::default()
            },
        )
        .unwrap();
        assert_eq!(report.steps.len(), steps);
        assert_eq!(report.stop, stop);
        assert_eq!(report.semantics, SemanticVerification::Exact);
        assert_eq!(graph, before);
    }
    let (graph, _, _) = fixture(2, &[t, t], 0, P::ZERO);
    let report = fuse_phase_gadgets(&graph, symbolic()).unwrap();
    // Source copy:16; first index/degrees/leaf scans:112; merge:52; final index:51.
    assert_eq!(report.work_consumed, 16 + 112 + 52 + 51);
    let options = GraphGadgetOptions {
        max_vertices: 8,
        max_edges: 8,
        max_steps: 1,
        max_work: 231,
        ..symbolic()
    };
    assert_eq!(
        fuse_phase_gadgets(&graph, options).unwrap().graph,
        report.graph
    );
    for max_work in 0..231 {
        assert!(matches!(
            fuse_phase_gadgets(
                &graph,
                GraphGadgetOptions {
                    max_work,
                    ..options
                }
            ),
            Err(Error::GraphLikeLimit(Some("max_work")))
        ));
    }
    for (options, name) in [
        (
            GraphGadgetOptions {
                max_vertices: 7,
                ..options
            },
            "max_vertices",
        ),
        (
            GraphGadgetOptions {
                max_edges: 7,
                ..options
            },
            "max_edges",
        ),
    ] {
        assert!(matches!(
            fuse_phase_gadgets(&graph, options),
            Err(Error::GraphLikeLimit(Some(n))) if n == name
        ));
    }
}
#[test]
fn nonmatching_or_boundary_attached_structures_are_unchanged() {
    let t = P::new(1, 4).unwrap();
    let mut examples = vec![];
    for (phases, axel) in [
        (vec![P::ZERO, t], P::ZERO),
        (vec![t, t], P::new(1, 1).unwrap()),
    ] {
        examples.push(fixture(2, &phases, 0, axel).0);
    }
    let (graph, support, gadgets) = fixture(3, &[t, t], 0, P::ZERO);
    let mut raw = graph.into_graph();
    let edge = raw
        .edges()
        .find(|(_, e)| e.endpoints.contains(&gadgets[1].0) && e.endpoints.contains(&support[0]))
        .map(|(id, _)| id)
        .unwrap();
    raw.remove_edge(edge).unwrap();
    examples.push(GraphLike::new(raw).unwrap());
    for attach_leaf in [false, true] {
        let (graph, _, gadgets) = fixture(2, &[t, t], 0, P::ZERO);
        let mut raw = graph.into_graph();
        let b = boundary(
            &mut raw,
            if attach_leaf {
                gadgets[0].1
            } else {
                gadgets[0].0
            },
        );
        let mut out = raw.outputs().to_vec();
        out.push(b);
        raw.set_boundaries(vec![], out).unwrap();
        examples.push(GraphLike::new(raw).unwrap());
    }
    examples.push(fixture(0, &[t, t], 0, P::ZERO).0);
    let mut raw = Graph::default();
    let a = z(&mut raw, P::ZERO);
    for _ in 0..2 {
        let l = z(&mut raw, t);
        raw.add_edge(a, l, EdgeKind::Hadamard).unwrap();
    }
    examples.push(GraphLike::new(raw).unwrap());
    for graph in examples {
        let report = fuse_phase_gadgets(&graph, GraphGadgetOptions::default()).unwrap();
        assert_eq!(report.graph, graph);
        assert_eq!(report.stop, StopReason::NoMatch);
        assert!(report.steps.is_empty());
        assert_eq!(report.semantics, SemanticVerification::Exact);
    }
    let empty = GraphLike::new(Graph::default()).unwrap();
    assert_eq!(
        fuse_phase_gadgets(
            &empty,
            GraphGadgetOptions {
                max_vertices: 0,
                max_edges: 0,
                max_steps: 0,
                max_work: 0,
                ..GraphGadgetOptions::default()
            }
        )
        .unwrap()
        .work_consumed,
        0
    );
    let report = fuse_phase_gadgets(&empty, symbolic()).unwrap();
    assert_eq!(report.semantics, SemanticVerification::NotRequested);
    assert!(report.steps.is_empty());
}
#[test]
fn symbolic_phases_and_arithmetic_failures_do_not_silently_change_the_source() {
    let (graph, _, _) = fixture(2, &[P::new(1, 3).unwrap(); 2], 0, P::ZERO);
    assert!(matches!(
        fuse_phase_gadgets(&graph, GraphGadgetOptions::default()),
        Err(Error::UnsupportedPhase)
    ));
    let report = fuse_phase_gadgets(&graph, symbolic()).unwrap();
    assert_eq!(report.steps[0].phase_after, P::new(2, 3).unwrap());
    assert_eq!(report.semantics, SemanticVerification::NotRequested);
    assert!(matches!(
        fuse_phase_gadgets(
            &graph,
            GraphGadgetOptions {
                verification: Verification::Exact(EvaluationLimits {
                    max_edges: 0,
                    ..limits()
                }),
                ..GraphGadgetOptions::default()
            }
        ),
        Err(Error::EvaluationLimit(Some("max_edges")))
    ));
    let unchanged = fuse_phase_gadgets(
        &graph,
        GraphGadgetOptions {
            max_steps: 0,
            verification: Verification::Exact(EvaluationLimits {
                max_edges: 0,
                ..limits()
            }),
            ..GraphGadgetOptions::default()
        },
    )
    .unwrap();
    assert_eq!(unchanged.graph, graph);
    assert_eq!(unchanged.semantics, SemanticVerification::Exact);
    let d = i128::MAX / 2;
    let (overflow, _, _) = fixture(
        2,
        &[P::new(1, d).unwrap(), P::new(1, d - 1).unwrap()],
        0,
        P::ZERO,
    );
    let before = overflow.clone();
    assert!(matches!(
        fuse_phase_gadgets(&overflow, symbolic()),
        Err(Error::ArithmeticOverflow)
    ));
    assert_eq!(overflow, before);
    let t = P::new(1, 4).unwrap();
    let (late_overflow, _, _) = fixture(2, &[t, t, P::new(1, d).unwrap()], 0, P::ZERO);
    let before = late_overflow.clone();
    assert!(matches!(
        fuse_phase_gadgets(&late_overflow, symbolic()),
        Err(Error::ArithmeticOverflow)
    ));
    assert_eq!(late_overflow, before);
    let (graph, _, _) = fixture(2, &[P::new(1, 4).unwrap(); 2], 0, P::ZERO);
    let mut raw = graph.into_graph();
    raw.multiply_scalar(C::new([1, 0, 0, 0], u32::MAX)).unwrap();
    let overflow = GraphLike::new(raw).unwrap();
    let before = overflow.clone();
    let result = fuse_phase_gadgets(&overflow, symbolic()).unwrap();
    assert_eq!(result.graph.graph().factor().sqrt2_power, -1);
    assert!(matches!(
        evaluate(result.graph.graph(), limits()),
        Err(Error::ArithmeticOverflow)
    ));
    assert_eq!(overflow, before);
}
#[test]
fn geometry_sparse_ids_order_and_zero_scalars_survive_fusion() {
    let (graph, _, _) = fixture(3, &[P::new(1, 4).unwrap(); 3], 7, P::ZERO);
    let mut raw = graph.into_graph().isometric_embed(3).unwrap();
    raw.space_mut()
        .add_site(Point::new(vec![2., 3., 4.]).unwrap())
        .unwrap();
    let space = raw.space().clone();
    let mut outputs = raw.outputs().to_vec();
    outputs.reverse();
    let input = outputs.pop().unwrap();
    raw.set_boundaries(vec![input], outputs).unwrap();
    let graph = GraphLike::new(raw).unwrap();
    let report = fuse_phase_gadgets(
        &graph,
        GraphGadgetOptions {
            verification: Verification::Exact(limits()),
            ..GraphGadgetOptions::default()
        },
    )
    .unwrap();
    assert_eq!(report.graph.graph().space(), &space);
    assert_eq!(report.graph.graph().inputs(), graph.graph().inputs());
    assert_eq!(report.graph.graph().outputs(), graph.graph().outputs());
    assert_eq!(
        evaluate(report.graph.graph(), limits()).unwrap(),
        evaluate(graph.graph(), limits()).unwrap()
    );
    let mut zero = graph.into_graph();
    zero.multiply_scalar(C::ZERO).unwrap();
    let zero = GraphLike::new(zero).unwrap();
    let report = fuse_phase_gadgets(
        &zero,
        GraphGadgetOptions {
            verification: Verification::Exact(limits()),
            ..GraphGadgetOptions::default()
        },
    )
    .unwrap();
    assert_eq!(report.graph.graph().scalar(), C::ZERO);
    assert_eq!(report.steps.len(), 2);
}
