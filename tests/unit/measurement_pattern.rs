// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use super::*;
use crate::{
    EdgeKind, Graph, NodeKind, diagram::DiagramLimits, measurement_pattern::ConditionalPauli,
};
fn example(n: usize, edges: usize, phases: &[P]) -> (GraphLike, Vec<NodeId>) {
    let mut graph = Graph::default();
    let site = graph.space().standard_site().unwrap();
    let ids: Vec<_> = (0..n)
        .map(|i| {
            graph
                .add_node(NodeKind::ZSpider, site, Some(phases[i]))
                .unwrap()
        })
        .collect();
    let mut bit = 0;
    for a in 0..n {
        for b in a + 1..n {
            if edges & (1 << bit) != 0 {
                graph.add_edge(ids[a], ids[b], EdgeKind::Hadamard).unwrap();
            }
            bit += 1;
        }
    }
    (GraphLike::new(graph).unwrap(), ids)
}
#[test]
fn correction_phases_follow_direct_graph_stabilizer_products() {
    let half = P::new(1, 2).unwrap();
    let one = P::new(1, 1).unwrap();
    // Independent products: K_v=X_v Z_neighbors; K_0 K_1=Y_0 Y_1 on one edge.
    for (phases, edges, u, set, past, phase, future) in [
        (vec![half], 0, 0, vec![0], vec![], half, vec![]),
        (
            vec![P::ZERO, P::ZERO],
            1,
            0,
            vec![1],
            vec![],
            P::ZERO,
            vec![(1, Pauli::X)],
        ),
        (
            vec![P::ZERO, P::ZERO],
            1,
            0,
            vec![0, 1],
            vec![],
            half,
            vec![(1, Pauli::Y)],
        ),
        (vec![P::ZERO, one], 1, 0, vec![1], vec![1], one, vec![]),
        (
            vec![P::ZERO, half],
            1,
            0,
            vec![0, 1],
            vec![1],
            P::new(3, 2).unwrap(),
            vec![],
        ),
        (
            vec![P::ZERO, P::new(3, 2).unwrap()],
            1,
            0,
            vec![0, 1],
            vec![1],
            half,
            vec![],
        ),
        (
            vec![P::ZERO, P::ZERO, half],
            1,
            0,
            vec![1],
            vec![2],
            P::ZERO,
            vec![(1, Pauli::X)],
        ),
    ] {
        let (graph, ids) = example(phases.len(), edges, &phases);
        let open = OpenGraph::new(&graph, 8, &mut 10000, Error::ExtractionLimit).unwrap();
        let resources = ids.iter().enumerate().map(|(i, &id)| (id, i)).collect();
        let flow = PauliFlowCertificate {
            layers: vec![],
            corrections: [(ids[u], set.iter().map(|&i| ids[i]).collect())]
                .into_iter()
                .collect(),
        };
        let past = past.iter().map(|&i| ids[i]).collect();
        let result = step(
            &graph,
            &open,
            &flow,
            ids[u],
            &past,
            &resources,
            &mut Work(10000),
        )
        .unwrap();
        assert_eq!(result.angle, phases[u].negated());
        assert_eq!(result.phase_correction, phase);
        assert_eq!(
            result.corrections,
            future
                .iter()
                .map(|&(qubit, axis)| ConditionalPauli { qubit, axis })
                .collect::<Vec<_>>()
        );
    }
}
#[test]
fn invalid_local_or_past_pauli_actions_are_not_used_as_a_flow_witness() {
    let (graph, ids) = example(2, 1, &[P::ZERO, P::ZERO]);
    let open = OpenGraph::new(&graph, 8, &mut 10000, Error::ExtractionLimit).unwrap();
    let resources = ids.iter().enumerate().map(|(i, &id)| (id, i)).collect();
    let mut flow = PauliFlowCertificate {
        layers: vec![],
        corrections: [(ids[0], BTreeSet::new())].into_iter().collect(),
    };
    assert!(matches!(
        step(
            &graph,
            &open,
            &flow,
            ids[0],
            &BTreeSet::new(),
            &resources,
            &mut Work(1000)
        ),
        Err(Error::InvalidPauliFlow)
    ));
    flow.corrections
        .insert(ids[0], [ids[0]].into_iter().collect());
    assert!(matches!(
        step(
            &graph,
            &open,
            &flow,
            ids[0],
            &[ids[1]].into_iter().collect(),
            &resources,
            &mut Work(1000)
        ),
        Err(Error::InvalidPauliFlow)
    ));
    assert!(matches!(
        step(
            &graph,
            &open,
            &flow,
            ids[0],
            &BTreeSet::new(),
            &resources,
            &mut Work(0)
        ),
        Err(Error::ExtractionLimit(Some("max_work")))
    ));
}
#[test]
fn explicit_identity_correction_is_harmless_to_rendering() {
    let (graph, _) = example(1, 0, &[P::new(1, 2).unwrap()]);
    let mut pattern = extract_measurement_pattern(&graph, PatternOptions::default()).unwrap();
    pattern.measurements[0].corrections.push(ConditionalPauli {
        qubit: 0,
        axis: Pauli::I,
    });
    assert_eq!(
        pattern
            .corrected_branch(&[true], DiagramLimits::default())
            .unwrap()
            .evaluate(crate::EvaluationLimits::default())
            .unwrap(),
        crate::evaluate(graph.graph(), crate::EvaluationLimits::default()).unwrap()
    );
}

#[test]
fn rectangular_pattern_rendering_retains_correlations_and_output_order() {
    for edges in 0..8 {
        for mut code in 0..64 {
            let phases: Vec<_> = (0..3)
                .map(|_| {
                    let p = P::new(code % 4, 2).unwrap();
                    code /= 4;
                    p
                })
                .collect();
            for output_order in [vec![2], vec![2, 1]] {
                let (graph, ids) = example(3, edges, &phases);
                let mut graph = graph.into_graph();
                let site = graph.space().standard_site().unwrap();
                let mut outputs = vec![];
                for &i in &output_order {
                    let boundary = graph.add_node(NodeKind::Boundary, site, None).unwrap();
                    graph.add_edge(ids[i], boundary, EdgeKind::Plain).unwrap();
                    outputs.push(boundary);
                }
                graph.set_boundaries(vec![], outputs).unwrap();
                let graph = GraphLike::new(graph).unwrap();
                let result = extract_measurement_pattern(&graph, PatternOptions::default());
                let pattern = match result {
                    Ok(p) => p,
                    Err(Error::NoPauliFlow) => continue,
                    Err(e) => panic!("{e}"),
                };
                assert!(matches!(
                    pattern.corrected_branch(&[], DiagramLimits::default()),
                    Err(Error::ShapeMismatch)
                ));
                let expected =
                    crate::evaluate(graph.graph(), crate::EvaluationLimits::default()).unwrap();
                for mask in 0..1 << pattern.measurements.len() {
                    let outcomes: Vec<_> = (0..pattern.measurements.len())
                        .map(|i| mask & (1 << i) != 0)
                        .collect();
                    assert_eq!(
                        pattern
                            .corrected_branch(&outcomes, DiagramLimits::default())
                            .unwrap()
                            .evaluate(crate::EvaluationLimits::default())
                            .unwrap(),
                        expected
                    );
                }
            }
        }
    }
}
