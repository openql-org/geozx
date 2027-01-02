// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{graphlike::*, rewrite::Verification, *};
fn exact() -> Verification {
    Verification::Exact(EvaluationLimits {
        max_edges: 512,
        max_entries: 4096,
        max_work: 20_000_000,
    })
}
fn vertex(g: &mut Graph, p: RationalPhase) -> NodeId {
    g.add_node(
        NodeKind::ZSpider,
        g.space().standard_site().unwrap(),
        Some(p),
    )
    .unwrap()
}
fn attach(g: &mut Graph, v: NodeId) -> NodeId {
    let b = g
        .add_node(NodeKind::Boundary, g.space().standard_site().unwrap(), None)
        .unwrap();
    g.add_edge(b, v, EdgeKind::Plain).unwrap();
    b
}
#[test]
fn local_complement_all_neighborhoods_and_signs() {
    for n in 0usize..=4 {
        for sign in [1, 3] {
            for mask in 0..(1usize << (n * (n.saturating_sub(1)) / 2)) {
                let mut g = Graph::default();
                let center = vertex(&mut g, RationalPhase::new(sign, 2).unwrap());
                let mut neighbors = vec![];
                let mut boundaries = vec![];
                for k in 0..n {
                    let v = vertex(&mut g, RationalPhase::new(k as i128, 4).unwrap());
                    neighbors.push(v);
                    g.add_edge(center, v, EdgeKind::Hadamard).unwrap();
                    boundaries.push(attach(&mut g, v));
                }
                let mut bit = 0;
                for i in 0..n {
                    for j in i + 1..n {
                        if mask & (1 << bit) != 0 {
                            g.add_edge(neighbors[i], neighbors[j], EdgeKind::Hadamard)
                                .unwrap();
                        }
                        bit += 1;
                    }
                }
                g.set_boundaries(vec![], boundaries).unwrap();
                let before = evaluate(
                    &g,
                    EvaluationLimits {
                        max_edges: 512,
                        max_work: 20_000_000,
                        ..EvaluationLimits::default()
                    },
                )
                .unwrap();
                let mut normalized = GraphLike::new(g.clone()).unwrap();
                let report = normalized.local_complement(center, exact()).unwrap();
                assert_eq!(report.removed, vec![center]);
                assert_eq!(
                    evaluate(normalized.graph(), EvaluationLimits::default()).unwrap(),
                    before
                );
                assert_eq!(g.outputs(), normalized.graph().outputs());
            }
        }
    }
}
#[test]
fn pivot_shared_neighbors_and_pauli_phases() {
    for a in 0..2 {
        for b in 0..2 {
            for mask in 0..64 {
                let mut g = Graph::default();
                let u = vertex(&mut g, RationalPhase::new(a, 1).unwrap());
                let v = vertex(&mut g, RationalPhase::new(b, 1).unwrap());
                g.add_edge(u, v, EdgeKind::Hadamard).unwrap();
                let mut outer = vec![];
                let mut boundaries = vec![];
                for k in 0..3 {
                    let w = vertex(&mut g, RationalPhase::new(k, 4).unwrap());
                    outer.push(w);
                    boundaries.push(attach(&mut g, w));
                    if mask & (1 << (2 * k)) != 0 {
                        g.add_edge(u, w, EdgeKind::Hadamard).unwrap();
                    }
                    if mask & (1 << (2 * k + 1)) != 0 {
                        g.add_edge(v, w, EdgeKind::Hadamard).unwrap();
                    }
                }
                g.add_edge(outer[0], outer[1], EdgeKind::Hadamard).unwrap();
                g.set_boundaries(vec![], boundaries).unwrap();
                let mut gl = GraphLike::new(g).unwrap();
                let report = gl.pivot(u, v, exact()).unwrap();
                assert_eq!(report.removed, vec![u, v]);
            }
        }
    }
}
#[test]
fn normalization_handles_generators_loops_and_parallel_edges() {
    for kind in [
        NodeKind::ZSpider,
        NodeKind::XSpider,
        NodeKind::Hadamard,
        NodeKind::Identity,
    ] {
        for edge in [EdgeKind::Plain, EdgeKind::Hadamard] {
            let mut g = Graph::default();
            let p = g.space().standard_site().unwrap();
            let a = g
                .add_node(
                    kind,
                    p,
                    if matches!(kind, NodeKind::ZSpider | NodeKind::XSpider) {
                        Some(RationalPhase::new(1, 4).unwrap())
                    } else {
                        None
                    },
                )
                .unwrap();
            g.add_edge(a, a, edge).unwrap();
            normalize(&g, GraphLikeLimits::default(), exact()).unwrap();
        }
    }
    for count in 1..=4 {
        for kind in [EdgeKind::Plain, EdgeKind::Hadamard] {
            let mut g = Graph::default();
            let a = vertex(&mut g, RationalPhase::ZERO);
            let b = vertex(&mut g, RationalPhase::new(1, 4).unwrap());
            for _ in 0..count {
                g.add_edge(a, b, kind).unwrap();
            }
            normalize(&g, GraphLikeLimits::default(), exact()).unwrap();
        }
    }
}
#[test]
fn normalization_repairs_boundary_edges_and_shared_spiders() {
    for kind in [EdgeKind::Plain, EdgeKind::Hadamard] {
        let mut g = Graph::default();
        let p = g.space().standard_site().unwrap();
        let i = g.add_node(NodeKind::Boundary, p, None).unwrap();
        let o = g.add_node(NodeKind::Boundary, p, None).unwrap();
        g.add_edge(i, o, kind).unwrap();
        g.set_boundaries(vec![i], vec![o]).unwrap();
        let gl = normalize(&g, GraphLikeLimits::default(), exact()).unwrap();
        assert_eq!(gl.graph().inputs(), &[i]);
        let source = gl.clone().into_graph();
        assert_eq!(source, *gl.graph());
    }
    let mut g = Graph::default();
    let v = vertex(&mut g, RationalPhase::ZERO);
    let a = attach(&mut g, v);
    let b = attach(&mut g, v);
    let c = attach(&mut g, v);
    g.set_boundaries(vec![a], vec![b, c]).unwrap();
    normalize(&g, GraphLikeLimits::default(), exact()).unwrap();
}
#[test]
fn rejected_forms_limits_and_atomic_errors() {
    let mut g = Graph::default();
    let z = vertex(&mut g, RationalPhase::ZERO);
    let x = g
        .add_node(
            NodeKind::XSpider,
            g.space().standard_site().unwrap(),
            Some(RationalPhase::ZERO),
        )
        .unwrap();
    assert_eq!(GraphLike::new(g.clone()), Err(Error::NotGraphLike));
    assert_eq!(
        normalize(
            &g,
            GraphLikeLimits {
                max_steps: 0,
                ..GraphLikeLimits::default()
            },
            exact()
        ),
        Err(Error::GraphLikeLimit(Some("max_steps")))
    );
    assert_eq!(
        normalize(
            &g,
            GraphLikeLimits {
                max_vertices: 0,
                ..GraphLikeLimits::default()
            },
            exact()
        ),
        Err(Error::GraphLikeLimit(Some("max_vertices")))
    );
    g.add_edge(z, x, EdgeKind::Transport).unwrap();
    assert_eq!(
        normalize(&g, GraphLikeLimits::default(), exact()),
        Err(Error::ExpectedOrdinaryZx)
    );
    let mut g = Graph::default();
    let v = vertex(&mut g, RationalPhase::ZERO);
    let b = attach(&mut g, v);
    g.set_boundaries(vec![b], vec![]).unwrap();
    let mut gl = GraphLike::new(g).unwrap();
    let before = gl.clone();
    assert_eq!(
        gl.local_complement(v, exact()),
        Err(Error::InvalidGraphRewrite)
    );
    assert_eq!(
        gl.local_complement(b, exact()),
        Err(Error::InvalidGraphRewrite)
    );
    assert_eq!(gl, before);
    let mut g = Graph::default();
    let a = vertex(&mut g, RationalPhase::ZERO);
    let b = vertex(&mut g, RationalPhase::ZERO);
    let mut gl = GraphLike::new(g).unwrap();
    assert_eq!(gl.pivot(a, b, exact()), Err(Error::InvalidGraphRewrite));
    assert_eq!(
        gl.local_complement(a, exact()),
        Err(Error::InvalidGraphRewrite)
    );
    assert!(gl.reduce(0, exact()).unwrap().steps.is_empty());
}

#[test]
fn structural_checks_and_explicit_unverified_mode() {
    let mut g = Graph::default();
    let a = vertex(&mut g, RationalPhase::ZERO);
    let b = vertex(&mut g, RationalPhase::ZERO);
    let edge = g.add_edge(a, b, EdgeKind::Plain).unwrap();
    assert_eq!(GraphLike::new(g.clone()), Err(Error::NotGraphLike));
    g.remove_edge(edge).unwrap();
    let x = attach(&mut g, a);
    let y = attach(&mut g, a);
    g.set_boundaries(vec![x], vec![y]).unwrap();
    assert_eq!(GraphLike::new(g.clone()), Err(Error::NotGraphLike));
    let gl = normalize(&g, GraphLikeLimits::default(), Verification::NotRequested).unwrap();
    assert_eq!(gl.graph().inputs(), &[x]);
    let mut g = Graph::default();
    let a = vertex(&mut g, RationalPhase::new(1, 2).unwrap());
    let mut gl = GraphLike::new(g).unwrap();
    assert_eq!(
        gl.local_complement(a, Verification::NotRequested)
            .unwrap()
            .semantics,
        geozx::rewrite::SemanticVerification::NotRequested
    );
    let mut g = Graph::default();
    let a = vertex(&mut g, RationalPhase::ZERO);
    let b = vertex(&mut g, RationalPhase::ZERO);
    g.add_edge(a, b, EdgeKind::Hadamard).unwrap();
    let mut gl = GraphLike::new(g).unwrap();
    assert_eq!(gl.reduce(1, exact()).unwrap().steps.len(), 1);
}

#[test]
fn overflow_and_verification_failures_are_atomic() {
    let mut g = Graph::default();
    let a = vertex(&mut g, RationalPhase::new(1, 2).unwrap());
    g.multiply_factor(GlobalFactor {
        sqrt2_power: i128::MAX,
        phase: RationalPhase::ZERO,
    })
    .unwrap();
    let mut gl = GraphLike::new(g).unwrap();
    let before = gl.clone();
    assert_eq!(
        gl.local_complement(a, Verification::NotRequested),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(gl, before);
    let mut g = Graph::default();
    vertex(&mut g, RationalPhase::new(1, 3).unwrap());
    let before = g.clone();
    assert_eq!(
        normalize(&g, GraphLikeLimits::default(), exact()),
        Err(Error::UnsupportedPhase)
    );
    assert_eq!(g, before);
    let mut g = Graph::default();
    let a = vertex(&mut g, RationalPhase::new(1, 2).unwrap());
    let mut gl = GraphLike::new(g).unwrap();
    let before = gl.clone();
    let tiny = Verification::Exact(EvaluationLimits {
        max_edges: 0,
        max_work: 0,
        ..EvaluationLimits::default()
    });
    assert_eq!(
        gl.local_complement(a, tiny),
        Err(Error::EvaluationLimit(Some("max_work")))
    );
    assert_eq!(gl, before);
}

#[test]
fn reduction_rolls_back_earlier_successes_when_a_later_scalar_overflows() {
    let mut g = Graph::default();
    for _ in 0..4 {
        vertex(&mut g, RationalPhase::new(1, 2).unwrap());
    }
    g.multiply_factor(GlobalFactor {
        sqrt2_power: i128::MAX - 2,
        phase: RationalPhase::ZERO,
    })
    .unwrap();
    let mut gl = GraphLike::new(g).unwrap();
    let original = gl.clone();
    assert_eq!(
        gl.reduce(4, Verification::NotRequested),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(gl, original);
}
#[test]
fn normalization_preserves_explicit_geometry_and_rejects_multiple_occupied_sites() {
    let mut space = EuclideanSpace::new(2);
    let p = space.add_site(Point::new(vec![2., 3.]).unwrap()).unwrap();
    let q = space.add_site(Point::new(vec![2., 3.]).unwrap()).unwrap();
    let mut g = Graph::new(space.clone());
    let a = g
        .add_node(NodeKind::XSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let gl = normalize(&g, GraphLikeLimits::default(), exact()).unwrap();
    assert_eq!(gl.graph().space(), &space);
    assert_eq!(gl.graph().node(a).unwrap().site, p);
    g.add_node(NodeKind::ZSpider, q, Some(RationalPhase::ZERO))
        .unwrap();
    assert_eq!(
        normalize(&g, GraphLikeLimits::default(), exact()),
        Err(Error::ExpectedOrdinaryZx)
    );
}

#[test]
fn reduction_stop_reason_distinguishes_exhaustion_from_caps() {
    use geozx::rewrite::StopReason;
    let mut g = Graph::default();
    let a = vertex(&mut g, RationalPhase::new(1, 2).unwrap());
    vertex(&mut g, RationalPhase::new(1, 2).unwrap());
    let mut gl = GraphLike::new(g).unwrap();
    let report = gl.reduce(0, exact()).unwrap();
    assert_eq!(report.stop, StopReason::StepLimit);
    assert!(report.steps.is_empty());
    let report = gl.reduce(1, exact()).unwrap();
    assert_eq!(report.stop, StopReason::StepLimit);
    assert_eq!(report.steps.len(), 1);
    assert_eq!(report.steps[0].removed, vec![a]);
    let report = gl.reduce(1, exact()).unwrap();
    assert_eq!(report.stop, StopReason::NoMatch);
    assert_eq!(report.steps.len(), 1);
    let report = gl.reduce(0, exact()).unwrap();
    assert_eq!(report.stop, StopReason::NoMatch);
    assert!(report.steps.is_empty());
}
