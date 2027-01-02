// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
#[path = "common/random.rs"]
mod random;
use geozx::{
    circuit::{Circuit, Gate},
    extraction::*,
    graphlike::*,
    rewrite::Verification,
    *,
};
use random::Random;
fn limits() -> EvaluationLimits {
    EvaluationLimits {
        max_edges: 2048,
        max_entries: 4096,
        max_work: 100_000_000,
    }
}
fn exact() -> Verification {
    Verification::Exact(limits())
}
fn roundtrip(g: &Graph, reduce: bool) {
    let source = g.clone();
    let mut gl = normalize(g, GraphLikeLimits::default(), exact()).unwrap();
    if reduce {
        gl.reduce(1024, exact()).unwrap();
    }
    let result = extract(
        &gl,
        ExtractionOptions {
            verification: exact(),
            ..ExtractionOptions::default()
        },
    )
    .unwrap();
    assert_eq!(
        evaluate(&result.to_graph().unwrap(), limits()).unwrap(),
        evaluate(g, limits()).unwrap()
    );
    assert_eq!(g, &source);
    assert_eq!(result.sites().len(), g.inputs().len());
    let _ = result.scalar();
    let _ = result.gates();
}
#[test]
fn identity_gates_and_small_clifford_t_roundtrips() {
    let space = Graph::default().space().clone();
    let site = space.standard_site().unwrap();
    roundtrip(&Graph::default(), false);
    for n in 1..=3 {
        let c = Circuit::new(space.clone(), vec![site; n]).unwrap();
        roundtrip(c.graph(), true);
    }
    for gate in [
        Gate::H(0),
        Gate::ZPhase {
            qubit: 0,
            phase: RationalPhase::new(1, 4).unwrap(),
        },
        Gate::XPhase {
            qubit: 1,
            phase: RationalPhase::new(3, 2).unwrap(),
        },
        Gate::Cnot {
            control: 0,
            target: 1,
        },
        Gate::Cnot {
            control: 1,
            target: 0,
        },
    ] {
        let mut c = Circuit::new(space.clone(), vec![site; 2]).unwrap();
        c.append(gate).unwrap();
        roundtrip(c.graph(), false);
        roundtrip(c.graph(), true);
    }
    for seed in 0..32u64 {
        let mut c = Circuit::new(space.clone(), vec![site; 3]).unwrap();
        let mut random = Random(seed);
        for _ in 0..8 {
            let q = random.below(3);
            let gate = match random.below(4) {
                0 => Gate::H(q),
                1 => Gate::ZPhase {
                    qubit: q,
                    phase: RationalPhase::new(random.below(8) as i128, 4).unwrap(),
                },
                2 => Gate::XPhase {
                    qubit: q,
                    phase: RationalPhase::new(1, 2).unwrap(),
                },
                _ => Gate::Cnot {
                    control: q,
                    target: (q + 1) % 3,
                },
            };
            c.append(gate).unwrap();
        }
        roundtrip(c.graph(), false);
        roundtrip(c.graph(), true);
    }
}
#[test]
fn permutations_and_scalars_are_preserved() {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let mut inputs = vec![];
    let mut outputs = vec![];
    for _ in 0..3 {
        inputs.push(g.add_node(NodeKind::Boundary, p, None).unwrap());
        outputs.push(g.add_node(NodeKind::Boundary, p, None).unwrap());
    }
    for q in 0..3 {
        g.add_edge(inputs[q], outputs[(q + 1) % 3], EdgeKind::Plain)
            .unwrap();
    }
    g.set_boundaries(inputs, outputs).unwrap();
    g.multiply_scalar(Cyclotomic8::omega(1)).unwrap();
    roundtrip(&g, true);
    g.add_node(
        NodeKind::ZSpider,
        p,
        Some(RationalPhase::new(1, 2).unwrap()),
    )
    .unwrap();
    roundtrip(&g, false);
}

#[test]
fn binary_frontier_elimination_is_required_and_scalar_exact() {
    // Every invertible 3x3 binary adjacency defines a scalar multiple of a
    // unitary Fourier/permutation map. Some have no degree-one output row.
    for bits in 0..512u32 {
        let data: Vec<_> = (0..9).map(|k| ((bits >> k) & 1) as u8).collect();
        if BinaryMatrix::new(3, 3, data.clone(), RankLimits::default())
            .unwrap()
            .rank(RankLimits::default())
            .unwrap()
            != 3
        {
            continue;
        }
        let mut g = Graph::default();
        let p = g.space().standard_site().unwrap();
        let mut left = vec![];
        let mut right = vec![];
        let mut inputs = vec![];
        let mut outputs = vec![];
        for _ in 0..3 {
            let a = g
                .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
                .unwrap();
            let b = g
                .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
                .unwrap();
            let i = g.add_node(NodeKind::Boundary, p, None).unwrap();
            let o = g.add_node(NodeKind::Boundary, p, None).unwrap();
            g.add_edge(i, a, EdgeKind::Plain).unwrap();
            g.add_edge(b, o, EdgeKind::Plain).unwrap();
            left.push(a);
            right.push(b);
            inputs.push(i);
            outputs.push(o);
        }
        for i in 0..3 {
            for j in 0..3 {
                if data[3 * i + j] == 1 {
                    g.add_edge(right[i], left[j], EdgeKind::Hadamard).unwrap();
                }
            }
        }
        g.set_boundaries(inputs, outputs).unwrap();
        roundtrip(&g, false);
    }
}

#[test]
fn extraction_reports_limits_stalls_and_unsupported_shapes() {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let a = g
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let b = g.add_node(NodeKind::Boundary, p, None).unwrap();
    g.add_edge(a, b, EdgeKind::Plain).unwrap();
    g.set_boundaries(vec![b], vec![]).unwrap();
    assert!(matches!(
        extract(&GraphLike::new(g).unwrap(), ExtractionOptions::default()),
        Err(Error::BoundaryTypeMismatch)
    ));
    let space = Graph::default().space().clone();
    let c = Circuit::new(space, vec![p]).unwrap();
    let gl = normalize(c.graph(), GraphLikeLimits::default(), exact()).unwrap();
    for (options, name) in [
        (
            ExtractionOptions {
                max_vertices: 0,
                ..ExtractionOptions::default()
            },
            "max_vertices",
        ),
        (
            ExtractionOptions {
                max_work: 0,
                ..ExtractionOptions::default()
            },
            "max_work",
        ),
    ] {
        assert!(matches!(extract(&gl, options), Err(Error::ExtractionLimit(Some(n))) if n == name));
    }
    // The gate budget covers pairs of H gates that cancel later; a wire has no gate.
    let options = ExtractionOptions {
        max_gates: 0,
        ..ExtractionOptions::default()
    };
    assert!(matches!(
        extract(&gl, options),
        Err(Error::ExtractionLimit(Some("max_gates")))
    ));
    let wire = extract(&gl, ExtractionOptions::default()).unwrap();
    assert!(wire.gates().is_empty());
    let mut g = Graph::default();
    let a = g
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let b = g
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let i = g.add_node(NodeKind::Boundary, p, None).unwrap();
    let o = g.add_node(NodeKind::Boundary, p, None).unwrap();
    g.add_edge(i, a, EdgeKind::Plain).unwrap();
    g.add_edge(b, o, EdgeKind::Plain).unwrap();
    g.set_boundaries(vec![i], vec![o]).unwrap();
    assert!(matches!(
        extract(&GraphLike::new(g).unwrap(), ExtractionOptions::default()),
        Err(Error::ExtractionStalled)
    ));
    let mut g = Graph::default();
    let a = g
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let b = g
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    g.add_edge(a, b, EdgeKind::Hadamard).unwrap();
    assert!(matches!(
        extract(&GraphLike::new(g).unwrap(), ExtractionOptions::default()),
        Err(Error::ExtractionStalled)
    ));
}

#[path = "common/circuits.rs"]
mod circuits;
#[test]
fn toffoli_extracts_after_normalization_and_clifford_reduction() {
    roundtrip(&circuits::toffoli(), true);
}

#[test]
fn all_gate_budget_boundaries_and_work_limits_are_enforced() {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let mut inputs = vec![];
    let mut outputs = vec![];
    for _ in 0..3 {
        inputs.push(g.add_node(NodeKind::Boundary, p, None).unwrap());
        outputs.push(g.add_node(NodeKind::Boundary, p, None).unwrap());
    }
    for q in 0..3 {
        g.add_edge(inputs[q], outputs[(q + 1) % 3], EdgeKind::Plain)
            .unwrap();
    }
    g.set_boundaries(inputs, outputs).unwrap();
    let gl = normalize(&g, GraphLikeLimits::default(), exact()).unwrap();
    let full = extract(&gl, ExtractionOptions::default()).unwrap();
    for max_gates in 0..full.gates().len() {
        assert!(matches!(
            extract(
                &gl,
                ExtractionOptions {
                    max_gates,
                    ..ExtractionOptions::default()
                }
            ),
            Err(Error::ExtractionLimit(Some("max_gates")))
        ));
    }
    assert!(
        extract(
            &gl,
            ExtractionOptions {
                max_gates: full.gates().len(),
                ..ExtractionOptions::default()
            }
        )
        .is_ok()
    );
    // Every smaller work budget is a typed failure, and a larger one changes nothing.
    let with_work = |max_work| {
        extract(
            &gl,
            ExtractionOptions {
                max_work,
                ..ExtractionOptions::default()
            },
        )
    };
    let enough = (0..10_000).find(|&work| with_work(work).is_ok()).unwrap();
    assert!(enough > gl.graph().node_count());
    for work in 0..enough {
        assert!(matches!(
            with_work(work),
            Err(Error::ExtractionLimit(Some("max_work")))
        ));
    }
    assert_eq!(with_work(enough).unwrap().gates(), full.gates());
    let unverified = extract(
        &gl,
        ExtractionOptions {
            verification: Verification::NotRequested,
            ..ExtractionOptions::default()
        },
    )
    .unwrap();
    assert_eq!(
        unverified.semantics,
        geozx::rewrite::SemanticVerification::NotRequested
    );
}

#[test]
fn extracted_program_retains_scalar_and_requires_explicit_geometry_forgetting() {
    let mut g = circuits::identity(1);
    g.multiply_scalar(Cyclotomic8::omega(1)).unwrap();
    let gl = normalize(&g, GraphLikeLimits::default(), exact()).unwrap();
    let c = extract(&gl, ExtractionOptions::default()).unwrap();
    let p = c
        .to_program(geozx::program::ProgramLimits::default())
        .unwrap();
    assert_eq!(p.scalar(), c.scalar());
    assert_eq!(
        evaluate(&p.to_graph().unwrap(), limits()).unwrap(),
        evaluate(&g, limits()).unwrap()
    );
    assert!(matches!(
        c.to_program(geozx::program::ProgramLimits {
            max_qubits: 0,
            max_gates: 0
        }),
        Err(Error::ProgramLimit(Some("max_qubits")))
    ));
    let mut space = EuclideanSpace::new(1);
    let site = space.add_site(Point::new(vec![1.]).unwrap()).unwrap();
    let geometric = g.embed_at(space, site).unwrap();
    let c = extract(
        &normalize(&geometric, GraphLikeLimits::default(), exact()).unwrap(),
        ExtractionOptions::default(),
    )
    .unwrap();
    assert_eq!(
        c.to_program(geozx::program::ProgramLimits::default()),
        Err(Error::ExpectedOrdinaryZx)
    );
}
