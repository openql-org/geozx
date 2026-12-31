// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use geozx::{
    circuit::Gate,
    diagram::DiagramLimits,
    extraction::{ExtractionOptions, extract},
    graphlike::{GraphLike, GraphLikeLimits, normalize},
    program::{Program, ProgramLimits},
    rewrite::Verification,
    *,
};
#[test]
fn unverified_extraction_does_not_materialize_a_long_cnot_circuit() {
    let program = Program::new(
        2,
        (0..253)
            .map(|i| Gate::Cnot {
                control: i % 2,
                target: 1 - i % 2,
            })
            .collect(),
        ProgramLimits::default(),
    )
    .unwrap();
    let diagram = program.to_diagram(DiagramLimits::default()).unwrap();
    let graph = normalize(
        diagram.unscaled_graph(),
        GraphLikeLimits {
            max_vertices: 2048,
            max_edges: 8192,
            max_steps: 10000,
        },
        Verification::NotRequested,
    )
    .unwrap();
    let result = extract(
        &graph,
        ExtractionOptions {
            max_vertices: 2048,
            max_gates: 20000,
            max_work: 100_000_000,
            verification: Verification::NotRequested,
        },
    );
    assert!(result.is_ok(), "unverified extraction failed: {result:?}");
}
#[test]
fn thirteen_eight_leg_clifford_stars_reduce_without_expanding_normalization() {
    let mut graph = Graph::default();
    let site = graph.space().standard_site().unwrap();
    for _ in 0..13 {
        let center = graph
            .add_node(
                NodeKind::ZSpider,
                site,
                Some(RationalPhase::new(1, 2).unwrap()),
            )
            .unwrap();
        for _ in 0..8 {
            let leaf = graph
                .add_node(
                    NodeKind::ZSpider,
                    site,
                    Some(RationalPhase::new(1, 4).unwrap()),
                )
                .unwrap();
            graph.add_edge(center, leaf, EdgeKind::Hadamard).unwrap();
        }
    }
    let source = graph.clone();
    let mut graph = GraphLike::new(graph).unwrap();
    let result = graph.reduce(13, Verification::NotRequested);
    assert!(result.is_ok(), "Clifford reduction failed: {result:?}");
    assert_eq!(result.unwrap().steps.len(), 13);
    let limits = EvaluationLimits {
        max_edges: 2048,
        max_entries: 65536,
        max_work: 100_000_000,
    };
    assert_eq!(
        evaluate(&source, limits).unwrap(),
        evaluate(graph.graph(), limits).unwrap()
    );
}

#[test]
fn four_thousand_cnots_keep_the_full_normalization_through_extraction() {
    let limits = ProgramLimits {
        max_qubits: 2,
        max_gates: 100_000,
    };
    let source = Program::new(
        2,
        (0..4000)
            .map(|i| Gate::Cnot {
                control: i % 2,
                target: 1 - i % 2,
            })
            .collect(),
        limits,
    )
    .unwrap();
    let graph = source
        .to_diagram(DiagramLimits::default())
        .unwrap()
        .to_factored_graph()
        .unwrap();
    let graph = normalize(
        &graph,
        GraphLikeLimits {
            max_vertices: 20000,
            max_edges: 65536,
            max_steps: 100_000,
        },
        Verification::NotRequested,
    )
    .unwrap();
    let result = extract(
        &graph,
        ExtractionOptions {
            max_vertices: 20000,
            max_gates: 100_000,
            max_work: 1_000_000_000,
            verification: Verification::NotRequested,
        },
    )
    .unwrap()
    .to_program(limits)
    .unwrap();
    assert_eq!(result.scalar_value().unwrap(), Cyclotomic8::ONE);
    assert!(
        geozx::stabilizer::equivalent_clifford_programs_up_to_global_phase(
            &source,
            &result,
            Default::default()
        )
        .unwrap()
    );
}

#[test]
fn deferred_factors_are_observed_by_all_scalar_consumers_and_cancel_before_expansion() {
    let factor = GlobalFactor {
        sqrt2_power: 1000,
        phase: RationalPhase::ZERO,
    };
    assert_eq!(
        factor
            .apply_to_cyclotomic8(Cyclotomic8::new([1, 0, 0, 0], 500))
            .unwrap(),
        Cyclotomic8::ONE
    );
    let mut graph = Graph::default();
    graph.multiply_factor(factor).unwrap();
    assert_eq!(graph.factor(), factor);
    graph
        .multiply_scalar(Cyclotomic8::new([1, 0, 0, 0], 500))
        .unwrap();
    assert_eq!(
        evaluate(&graph, EvaluationLimits::default())
            .unwrap()
            .data(),
        &[Cyclotomic8::ONE]
    );
    assert_eq!(
        evaluate_reference(&graph, EvaluationLimits::default())
            .unwrap()
            .data(),
        &[Cyclotomic8::ONE]
    );
    let approx = geozx::numeric::evaluate_complex(&graph, EvaluationLimits::default()).unwrap();
    assert!((approx.data()[0].re - 1.).abs() < 1e-12);
    assert_eq!(graph.adjoint().unwrap().factor(), factor.conjugate());
    let mut a = Graph::default();
    a.multiply_factor(factor).unwrap();
    let mut b = Graph::default();
    b.multiply_factor(GlobalFactor {
        sqrt2_power: -1000,
        phase: RationalPhase::ZERO,
    })
    .unwrap();
    for joined in [
        a.tensor(&b).unwrap(),
        a.compose(&b).unwrap(),
        b.tensor(&a).unwrap(),
        b.compose(&a).unwrap(),
    ] {
        assert_eq!(
            evaluate(&joined, EvaluationLimits::default())
                .unwrap()
                .data(),
            &[Cyclotomic8::ONE]
        );
    }
    let mut phase = Graph::default();
    phase
        .multiply_factor(GlobalFactor {
            sqrt2_power: 0,
            phase: RationalPhase::new(1, 3).unwrap(),
        })
        .unwrap();
    assert_eq!(
        phase.adjoint().unwrap().factor().phase,
        RationalPhase::new(5, 3).unwrap()
    );
    assert_eq!(
        evaluate(&phase, EvaluationLimits::default()),
        Err(Error::UnsupportedPhase)
    );
    assert_eq!(
        evaluate_reference(&phase, EvaluationLimits::default()),
        Err(Error::UnsupportedPhase)
    );
    phase.multiply_scalar(Cyclotomic8::ZERO).unwrap();
    assert_eq!(
        evaluate(&phase, EvaluationLimits::default()),
        Err(Error::UnsupportedPhase)
    );
    let mut program = Program::new(1, vec![Gate::H(0)], Default::default()).unwrap();
    program
        .multiply_factor(GlobalFactor {
            sqrt2_power: 0,
            phase: RationalPhase::new(1, 3).unwrap(),
        })
        .unwrap();
    let other = Program::new(1, vec![Gate::H(0)], Default::default()).unwrap();
    assert!(
        geozx::stabilizer::equivalent_clifford_programs_up_to_global_phase(
            &program,
            &other,
            Default::default()
        )
        .unwrap()
    );
    assert_eq!(
        geozx::stabilizer::StabilizerState::from_program(&program, Default::default()),
        Err(Error::UnsupportedStabilizerOperation)
    );
    let mut normalized = other.clone();
    normalized.multiply_scalar(Cyclotomic8::integer(2)).unwrap();
    normalized
        .multiply_factor(GlobalFactor {
            sqrt2_power: -2,
            phase: RationalPhase::ZERO,
        })
        .unwrap();
    assert!(
        geozx::stabilizer::equivalent_clifford_programs_up_to_global_phase(
            &normalized,
            &other,
            Default::default()
        )
        .unwrap()
    );
    let before = graph.clone();
    graph
        .multiply_factor(GlobalFactor {
            sqrt2_power: i128::MAX,
            phase: RationalPhase::ZERO,
        })
        .unwrap_err();
    assert_eq!(graph, before);
}

#[test]
fn extraction_retains_an_unexpandable_global_factor_without_evaluating_it() {
    let mut graph = Graph::default();
    let factor = GlobalFactor {
        sqrt2_power: 1000,
        phase: RationalPhase::ZERO,
    };
    graph.multiply_factor(factor).unwrap();
    let graph = GraphLike::new(graph).unwrap();
    let result = extract(
        &graph,
        ExtractionOptions {
            verification: Verification::NotRequested,
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(result.factor(), factor);
    assert_eq!(
        result.to_program(Default::default()).unwrap().factor(),
        factor
    );
    let mut graph = Graph::default();
    let p = graph.space().standard_site().unwrap();
    let a = graph
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let b = graph
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    graph.add_edge(a, b, EdgeKind::Hadamard).unwrap();
    graph
        .multiply_factor(GlobalFactor {
            sqrt2_power: i128::MAX,
            phase: RationalPhase::ZERO,
        })
        .unwrap();
    let mut graph = GraphLike::new(graph).unwrap();
    let before = graph.clone();
    assert_eq!(
        graph.pivot(a, b, Verification::NotRequested),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(graph, before);
}

#[test]
fn dyadic_coefficient_cancellation_precedes_a_potentially_overflowing_product() {
    let c = 1i128 << 126;
    assert_eq!(
        Cyclotomic8::new([0, c, 0, -c], 0)
            .checked_mul(Cyclotomic8::inv_sqrt_two())
            .unwrap(),
        Cyclotomic8::integer(c)
    );
}
