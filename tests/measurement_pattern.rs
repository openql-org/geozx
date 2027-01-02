// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{
    diagram::DiagramLimits, graphlike::GraphLike, measurement_pattern::*, pauli_flow::*,
    rewrite::*, *,
};
fn limits() -> EvaluationLimits {
    EvaluationLimits {
        max_edges: 4096,
        max_entries: 1 << 14,
        max_work: 100_000_000,
    }
}
fn make_graph(
    n: usize,
    edges: usize,
    phases: &[RationalPhase],
    inputs: &[usize],
    outputs: &[usize],
) -> (GraphLike, Vec<NodeId>) {
    let mut g = Graph::default();
    let site = g.space().standard_site().unwrap();
    let vertices: Vec<_> = phases
        .iter()
        .take(n)
        .map(|&phase| g.add_node(NodeKind::ZSpider, site, Some(phase)).unwrap())
        .collect();
    let mut bit = 0;
    for a in 0..n {
        for b in a + 1..n {
            if edges & (1 << bit) != 0 {
                g.add_edge(vertices[a], vertices[b], EdgeKind::Hadamard)
                    .unwrap();
            }
            bit += 1;
        }
    }
    let mut boundary_lists = vec![];
    for list in [inputs, outputs] {
        let mut boundaries = vec![];
        for &i in list {
            let boundary = g.add_node(NodeKind::Boundary, site, None).unwrap();
            if i % 2 == 0 {
                g.add_edge(boundary, vertices[i], EdgeKind::Plain).unwrap();
            } else {
                g.add_edge(vertices[i], boundary, EdgeKind::Plain).unwrap();
            }
            boundaries.push(boundary);
        }
        boundary_lists.push(boundaries);
    }
    g.set_boundaries(boundary_lists[0].clone(), boundary_lists[1].clone())
        .unwrap();
    (GraphLike::new(g).unwrap(), vertices)
}
#[test]
fn every_corrected_branch_equals_the_source_for_small_graphs_including_global_phase() {
    let options = PatternOptions {
        verification: Verification::NotRequested,
        ..PatternOptions::default()
    };
    let mut found = 0;
    let mut nontrivial_phases = 0;
    let mut y_corrections = 0;
    for n in 0usize..=3 {
        for edges in 0..1 << (n * (n.saturating_sub(1)) / 2) {
            for mut code in 0..4usize.pow(n as u32) {
                let phases: Vec<_> = (0..n)
                    .map(|_| {
                        let p = RationalPhase::new((code % 4) as i128, 2).unwrap();
                        code /= 4;
                        p
                    })
                    .collect();
                for inputs in [vec![], if n > 1 { vec![0] } else { vec![] }] {
                    for outputs in [vec![], if n > 0 { vec![n - 1] } else { vec![] }] {
                        if inputs.iter().any(|v| outputs.contains(v)) {
                            continue;
                        }
                        let (graph, vertices) = make_graph(n, edges, &phases, &inputs, &outputs);
                        let labels = xy_measurements(&graph, options.flow).unwrap();
                        let result = extract_measurement_pattern(&graph, options);
                        if matches!(
                            find_pauli_flow(&graph, &labels, options.flow).unwrap(),
                            PauliFlowSearch::NoFlow { .. }
                        ) {
                            assert!(matches!(result, Err(Error::NoPauliFlow)));
                            continue;
                        }
                        let pattern = result
                            .unwrap_or_else(|e| panic!("n={n},E={edges}, phases={phases:?}: {e}"));
                        found += 1;
                        let expected = evaluate(graph.graph(), limits()).unwrap();
                        assert_eq!(pattern.semantics(), SemanticVerification::NotRequested);
                        assert_eq!(pattern.inputs().len(), inputs.len());
                        assert_eq!(pattern.outputs().len(), outputs.len());
                        validate_pauli_flow(&graph, &labels, pattern.flow(), options.flow).unwrap();
                        for step in pattern.measurements() {
                            nontrivial_phases +=
                                usize::from(step.phase_correction != RationalPhase::ZERO);
                            y_corrections += step
                                .corrections
                                .iter()
                                .filter(|p| p.axis == geozx::pauli::Pauli::Y)
                                .count();
                        }
                        assert_eq!(
                            pattern
                                .to_diagram(DiagramLimits::default())
                                .unwrap()
                                .evaluate(limits())
                                .unwrap(),
                            expected
                        );
                        for branch in 0..1 << pattern.measurements().len() {
                            let outcomes: Vec<_> = (0..pattern.measurements().len())
                                .map(|i| branch & (1 << i) != 0)
                                .collect();
                            let diagram = pattern
                                .corrected_branch(&outcomes, DiagramLimits::default())
                                .unwrap();
                            diagram.unscaled_graph().validate().unwrap();
                            assert_eq!(
                                diagram.evaluate(limits()).unwrap(),
                                expected,
                                "n={n},E={edges}, phases={phases:?}, outcomes={outcomes:?}"
                            );
                            // Uncorrected branch is the original tensor with measured phases shifted by pi.
                            let mut shifted_phases = phases.clone();
                            for (step, &outcome) in pattern.measurements().iter().zip(&outcomes) {
                                if outcome {
                                    let i =
                                        vertices.iter().position(|&v| v == step.vertex).unwrap();
                                    shifted_phases[i] = step
                                        .angle
                                        .negated()
                                        .checked_add(RationalPhase::new(1, 1).unwrap())
                                        .unwrap();
                                }
                            }
                            let (shifted, _) =
                                make_graph(n, edges, &shifted_phases, &inputs, &outputs);
                            assert_eq!(
                                pattern
                                    .postselected_branch(&outcomes, DiagramLimits::default())
                                    .unwrap()
                                    .evaluate(limits())
                                    .unwrap(),
                                evaluate(shifted.graph(), limits()).unwrap()
                            );
                        }
                    }
                }
            }
        }
    }
    assert!(found > 100);
    assert!(nontrivial_phases > 100);
    assert!(y_corrections > 0);
}
#[test]
fn input_and_output_permutations_and_source_scalars_are_retained() {
    let p = RationalPhase::new(1, 4).unwrap();
    // Disjoint H wires 0--2 and 1--3 with deliberately reordered interfaces.
    for inputs in [vec![0, 1], vec![1, 0]] {
        for outputs in [vec![2, 3], vec![3, 2]] {
            let (mut graph, vertices) =
                make_graph(4, 18, &[p, RationalPhase::ZERO, p, p], &inputs, &outputs);
            let mut g = graph.into_graph();
            g.multiply_scalar(Cyclotomic8::omega(3)).unwrap();
            graph = GraphLike::new(g).unwrap();
            let pattern = extract_measurement_pattern(
                &graph,
                PatternOptions {
                    verification: Verification::Exact(limits()),
                    ..PatternOptions::default()
                },
            )
            .unwrap();
            assert_eq!(
                pattern.inputs(),
                inputs.iter().map(|&i| vertices[i]).collect::<Vec<_>>()
            );
            assert_eq!(
                pattern.outputs(),
                outputs.iter().map(|&i| vertices[i]).collect::<Vec<_>>()
            );
            assert_eq!(pattern.scalar(), Cyclotomic8::omega(3));
            assert_eq!(pattern.normalization().sqrt2_power, 2);
            assert_eq!(pattern.semantics(), SemanticVerification::Exact);
            assert_eq!(pattern.resource_qubit(vertices[inputs[0]]), Some(0));
            assert_eq!(pattern.resource_qubit(graph.graph().inputs()[0]), None);
            assert!(!pattern.commands().is_empty());
            let expected = evaluate(graph.graph(), limits()).unwrap();
            for a in [false, true] {
                for b in [false, true] {
                    assert_eq!(
                        pattern
                            .corrected_branch(&[a, b], DiagramLimits::default())
                            .unwrap()
                            .evaluate(limits())
                            .unwrap(),
                        expected
                    );
                }
            }
        }
    }
}
#[test]
fn non_clifford_measurement_angles_preserve_full_branch_phases_without_implicit_verification() {
    let phases = [
        RationalPhase::new(1, 3).unwrap(),
        RationalPhase::new(1, 2).unwrap(),
        RationalPhase::new(3, 2).unwrap(),
        RationalPhase::new(1, 5).unwrap(),
    ];
    // Path edges 0--1,1--2,2--3: bits 0,3,5.
    let (graph, _) = make_graph(4, 41, &phases, &[0], &[3]);
    assert!(matches!(
        extract_measurement_pattern(
            &graph,
            PatternOptions {
                verification: Verification::Exact(limits()),
                ..PatternOptions::default()
            }
        ),
        Err(Error::UnsupportedPhase)
    ));
    let pattern = extract_measurement_pattern(
        &graph,
        PatternOptions {
            verification: Verification::NotRequested,
            ..PatternOptions::default()
        },
    )
    .unwrap();
    let expected = geozx::numeric::evaluate_complex(graph.graph(), limits()).unwrap();
    for mask in 0..8 {
        let outcomes: Vec<_> = (0..3).map(|i| mask & (1 << i) != 0).collect();
        let matrix = pattern
            .corrected_branch(&outcomes, DiagramLimits::default())
            .unwrap()
            .evaluate_complex(limits())
            .unwrap();
        for (a, b) in matrix.data().iter().zip(expected.data()) {
            assert!(
                (a.re - b.re).abs() < 1e-11 && (a.im - b.im).abs() < 1e-11,
                "branch={outcomes:?}"
            );
        }
    }
}
#[test]
fn limits_shape_errors_and_factor_multiplication_remain_atomic() {
    let (graph, _) = make_graph(1, 0, &[RationalPhase::new(1, 2).unwrap()], &[], &[]);
    let pattern = extract_measurement_pattern(&graph, PatternOptions::default()).unwrap();
    assert_eq!(
        pattern.corrected_branch(&[], DiagramLimits::default()),
        Err(Error::ShapeMismatch)
    );
    for (options, name) in [
        (
            PatternOptions {
                max_operations: 0,
                ..PatternOptions::default()
            },
            "max_operations",
        ),
        (
            PatternOptions {
                max_work: 0,
                ..PatternOptions::default()
            },
            "max_work",
        ),
    ] {
        assert!(matches!(
            extract_measurement_pattern(&graph, options),
            Err(Error::ExtractionLimit(Some(n))) if n == name
        ));
    }
    assert!(matches!(
        extract_measurement_pattern(
            &graph,
            PatternOptions {
                flow: PauliFlowLimits {
                    max_work: 0,
                    ..PauliFlowLimits::default()
                },
                ..PatternOptions::default()
            }
        ),
        Err(Error::PauliFlowLimit(Some("max_work")))
    ));
    assert!(matches!(
        extract_measurement_pattern(
            &graph,
            PatternOptions {
                diagram_limits: DiagramLimits { max_vertices: 0 },
                ..PatternOptions::default()
            }
        ),
        Err(Error::ConstructionLimit(Some("max_vertices")))
    ));
    assert!(matches!(
        pattern.corrected_branch(&[true], DiagramLimits { max_vertices: 0 }),
        Err(Error::ConstructionLimit(Some("max_vertices")))
    ));
    // Canonical isolated Y needs preparation+H+phase+H+projection = five operations.
    let limited = extract_measurement_pattern(
        &graph,
        PatternOptions {
            max_operations: 5,
            ..PatternOptions::default()
        },
    )
    .unwrap();
    assert!(matches!(
        limited.corrected_branch(&[true], DiagramLimits::default()),
        Err(Error::ExtractionLimit(Some("max_operations")))
    ));
    let mut diagram = pattern.to_diagram(DiagramLimits::default()).unwrap();
    diagram
        .multiply_factor(GlobalFactor {
            sqrt2_power: 0,
            phase: RationalPhase::new(1, 3).unwrap(),
        })
        .unwrap();
    assert_eq!(diagram.factor().phase, RationalPhase::new(1, 3).unwrap());
    let before = diagram.clone();
    assert_eq!(
        diagram.multiply_factor(GlobalFactor {
            sqrt2_power: i128::MAX,
            phase: RationalPhase::ZERO
        }),
        Ok(())
    );
    let large = diagram.clone();
    assert_eq!(
        diagram.multiply_factor(GlobalFactor {
            sqrt2_power: 1,
            phase: RationalPhase::ZERO
        }),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(diagram, large);
    assert_ne!(diagram, before);
}

#[test]
fn dense_output_states_empty_interfaces_and_geometric_sites_keep_their_semantics() {
    let (graph, _) = make_graph(
        6,
        (1 << 15) - 1,
        &[RationalPhase::ZERO; 6],
        &[],
        &[5, 4, 3, 2, 1, 0],
    );
    let pattern = extract_measurement_pattern(
        &graph,
        PatternOptions {
            verification: Verification::Exact(limits()),
            ..PatternOptions::default()
        },
    )
    .unwrap();
    assert_eq!(pattern.normalization().sqrt2_power, -9);
    assert_eq!(
        pattern
            .corrected_branch(&[], DiagramLimits::default())
            .unwrap()
            .evaluate(limits())
            .unwrap(),
        evaluate(graph.graph(), limits()).unwrap()
    );
    let mut space = EuclideanSpace::new(2);
    let site = space.add_site(Point::new(vec![7., 11.]).unwrap()).unwrap();
    space.add_site(Point::new(vec![-3., 9.]).unwrap()).unwrap();
    let mut g = Graph::new(space.clone());
    g.add_node(
        NodeKind::ZSpider,
        site,
        Some(RationalPhase::new(1, 2).unwrap()),
    )
    .unwrap();
    g.multiply_scalar(Cyclotomic8::ZERO).unwrap();
    let graph = GraphLike::new(g).unwrap();
    let pattern = extract_measurement_pattern(&graph, PatternOptions::default()).unwrap();
    let diagram = pattern
        .corrected_branch(&[true], DiagramLimits::default())
        .unwrap();
    assert_eq!(diagram.unscaled_graph().space(), &space);
    assert_eq!(
        diagram.evaluate(limits()).unwrap().data(),
        &[Cyclotomic8::ZERO]
    );
    let graph = GraphLike::new(Graph::new(EuclideanSpace::new(2))).unwrap();
    let pattern = extract_measurement_pattern(
        &graph,
        PatternOptions {
            max_operations: 0,
            max_work: 0,
            ..PatternOptions::default()
        },
    )
    .unwrap();
    assert!(pattern.inputs().is_empty());
    assert!(pattern.outputs().is_empty());
    assert_eq!(
        pattern
            .to_diagram(DiagramLimits::default())
            .unwrap()
            .unscaled_graph()
            .space()
            .dimension(),
        2
    );
}

#[test]
fn source_node_ids_need_not_be_dense_resource_wire_indices() {
    let mut graph = Graph::default();
    let site = graph.space().standard_site().unwrap();
    let input = graph.add_node(NodeKind::Boundary, site, None).unwrap();
    let a = graph
        .add_node(
            NodeKind::ZSpider,
            site,
            Some(RationalPhase::new(1, 4).unwrap()),
        )
        .unwrap();
    let output = graph.add_node(NodeKind::Boundary, site, None).unwrap();
    let b = graph
        .add_node(
            NodeKind::ZSpider,
            site,
            Some(RationalPhase::new(1, 2).unwrap()),
        )
        .unwrap();
    graph.add_edge(input, a, EdgeKind::Plain).unwrap();
    graph.add_edge(a, b, EdgeKind::Hadamard).unwrap();
    graph.add_edge(b, output, EdgeKind::Plain).unwrap();
    graph.set_boundaries(vec![input], vec![output]).unwrap();
    let graph = GraphLike::new(graph).unwrap();
    assert!(matches!(
        geozx::gflow::find_gflow(&graph, geozx::gflow::GFlowLimits::default()).unwrap(),
        geozx::gflow::GFlowSearch::Found(_)
    ));
    let pattern = extract_measurement_pattern(&graph, PatternOptions::default()).unwrap();
    assert_eq!(pattern.resource_qubit(a), Some(0));
    assert_eq!(pattern.resource_qubit(b), Some(1));
    assert_eq!(pattern.resource_qubit(input), None);
    assert_eq!(
        pattern
            .corrected_branch(&[true], DiagramLimits::default())
            .unwrap()
            .evaluate(limits())
            .unwrap(),
        evaluate(graph.graph(), limits()).unwrap()
    );
}
