// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{
    extraction::{ExtractionOptions, extract_certified},
    gflow::*,
    graphlike::GraphLike,
    *,
};
fn open(n: usize, mask: usize) -> (GraphLike, Vec<NodeId>) {
    let mut g = Graph::default();
    let site = g.space().standard_site().unwrap();
    let vertices: Vec<_> = (0..n)
        .map(|k| {
            g.add_node(
                NodeKind::ZSpider,
                site,
                Some(RationalPhase::new(k as i128, 4).unwrap()),
            )
            .unwrap()
        })
        .collect();
    let mut bit = 0;
    for a in 0..n {
        for b in a + 1..n {
            if mask & (1 << bit) != 0 {
                g.add_edge(vertices[a], vertices[b], EdgeKind::Hadamard)
                    .unwrap();
            }
            bit += 1;
        }
    }
    let i = g.add_node(NodeKind::Boundary, site, None).unwrap();
    let o = g.add_node(NodeKind::Boundary, site, None).unwrap();
    g.add_edge(i, vertices[0], EdgeKind::Plain).unwrap();
    g.add_edge(vertices[n - 1], o, EdgeKind::Plain).unwrap();
    g.set_boundaries(vec![i], vec![o]).unwrap();
    (GraphLike::new(g).unwrap(), vertices)
}
fn brute(n: usize, mask: usize) -> bool {
    let mut adjacency = vec![0usize; n];
    let mut bit = 0;
    for a in 0..n {
        for b in a + 1..n {
            if mask & (1 << bit) != 0 {
                adjacency[a] |= 1 << b;
                adjacency[b] |= 1 << a;
            }
            bit += 1;
        }
    }
    let measured = (1 << (n - 1)) - 1;
    let mut future = 1 << (n - 1);
    loop {
        let mut next = future;
        for u in 0..n - 1 {
            if future & (1 << u) != 0 {
                continue;
            }
            for subset in 0..1 << n {
                if subset & 1 != 0 || subset & !future != 0 {
                    continue;
                }
                let odd = (0..n).fold(0, |bits, v| {
                    bits | (((adjacency[v] & subset).count_ones() as usize & 1) << v)
                });
                if odd & measured == 1 << u {
                    next |= 1 << u;
                    break;
                }
            }
        }
        if next == future {
            return future == (1 << n) - 1;
        }
        future = next;
    }
}
#[test]
fn search_matches_definition_by_exhaustive_subsets_for_all_small_open_graphs() {
    for n in 2..=6 {
        for mask in 0..1 << (n * (n - 1) / 2) {
            let (graph, _) = open(n, mask);
            let search = find_gflow(&graph, GFlowLimits::default()).unwrap();
            assert_eq!(
                matches!(search, GFlowSearch::Found(_)),
                brute(n, mask),
                "n={n} mask={mask}"
            );
            if let GFlowSearch::Found(certificate) = search {
                validate_gflow(&graph, &certificate, GFlowLimits::default()).unwrap();
                if n <= 4 {
                    let extracted = extract_certified(
                        &graph,
                        ExtractionOptions::default(),
                        GFlowLimits::default(),
                    )
                    .unwrap();
                    assert_eq!(
                        evaluate(
                            &extracted.circuit.to_graph().unwrap(),
                            EvaluationLimits::default()
                        )
                        .unwrap(),
                        evaluate(graph.graph(), EvaluationLimits::default()).unwrap()
                    );
                }
            }
        }
    }
}
#[test]
fn invalid_certificates_limits_and_no_flow_are_distinct() {
    let (graph, vertices) = open(3, 5); // path 0--1--2
    let GFlowSearch::Found(certificate) = find_gflow(&graph, GFlowLimits::default()).unwrap()
    else {
        panic!("path has flow");
    };
    let mut corruptions = vec![];
    let mut c = certificate.clone();
    c.layers.push(vec![]);
    corruptions.push(c);
    let mut c = certificate.clone();
    c.layers[0].push(vertices[0]);
    corruptions.push(c);
    let mut c = certificate.clone();
    c.layers[1].push(vertices[2]);
    corruptions.push(c);
    let mut c = certificate.clone();
    c.corrections.remove(&vertices[0]);
    corruptions.push(c);
    let mut c = certificate.clone();
    c.corrections
        .insert(vertices[0], [vertices[0]].into_iter().collect());
    corruptions.push(c);
    let mut c = certificate.clone();
    c.corrections
        .insert(vertices[0], [vertices[2]].into_iter().collect());
    corruptions.push(c);
    let mut c = certificate.clone();
    c.layers = vec![vec![]; 20];
    corruptions.push(c);
    let mut c = certificate.clone();
    c.layers.pop();
    corruptions.push(c);
    for c in corruptions {
        assert_eq!(
            validate_gflow(&graph, &c, GFlowLimits::default()),
            Err(Error::InvalidGFlow)
        );
    }
    for (limits, name) in [
        (
            GFlowLimits {
                max_vertices: 2,
                ..GFlowLimits::default()
            },
            "max_vertices",
        ),
        (
            GFlowLimits {
                max_work: 0,
                ..GFlowLimits::default()
            },
            "max_work",
        ),
    ] {
        assert_eq!(
            find_gflow(&graph, limits),
            Err(Error::GFlowLimit(Some(name)))
        );
        assert_eq!(
            validate_gflow(&graph, &certificate, limits),
            Err(Error::GFlowLimit(Some(name)))
        );
    }
    let (graph, _) = open(2, 0);
    assert!(matches!(
        find_gflow(&graph, GFlowLimits::default()).unwrap(),
        GFlowSearch::NoFlow { .. }
    ));
    assert!(matches!(
        extract_certified(&graph, ExtractionOptions::default(), GFlowLimits::default()),
        Err(Error::NoGFlow)
    ));
    let graph = GraphLike::new(Graph::default()).unwrap();
    let GFlowSearch::Found(c) = find_gflow(&graph, GFlowLimits::default()).unwrap() else {
        panic!("empty flow");
    };
    validate_gflow(&graph, &c, GFlowLimits::default()).unwrap();
}

#[test]
fn rectangular_preparation_flows_are_checked_without_claiming_square_extraction() {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let a = g
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let b = g
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    g.add_edge(a, b, EdgeKind::Hadamard).unwrap();
    let o = g.add_node(NodeKind::Boundary, p, None).unwrap();
    g.add_edge(b, o, EdgeKind::Plain).unwrap();
    g.set_boundaries(vec![], vec![o]).unwrap();
    let graph = GraphLike::new(g).unwrap();
    let GFlowSearch::Found(flow) = find_gflow(&graph, GFlowLimits::default()).unwrap() else {
        panic!("path preparation has flow");
    };
    validate_gflow(&graph, &flow, GFlowLimits::default()).unwrap();
    assert!(matches!(
        extract_certified(&graph, ExtractionOptions::default(), GFlowLimits::default()),
        Err(Error::BoundaryTypeMismatch)
    ));
}

#[test]
fn input_membership_is_rejected_even_when_order_and_odd_neighborhoods_are_valid() {
    // Input v0 is the center of v1--v0--v2(output). The witness satisfies
    // focused parity and all strict layer constraints; only g(v1)'s use of
    // the input v0 is forbidden.
    let (graph, v) = open(3, 3);
    let c = GFlowCertificate {
        layers: vec![vec![v[2]], vec![v[0]], vec![v[1]]],
        corrections: [
            (v[0], [v[2]].into_iter().collect()),
            (v[1], [v[0]].into_iter().collect()),
        ]
        .into_iter()
        .collect(),
    };
    assert_eq!(
        validate_gflow(&graph, &c, GFlowLimits::default()),
        Err(Error::InvalidGFlow)
    );
}
#[test]
fn same_layer_correction_is_rejected_even_when_input_exclusion_and_parity_are_valid() {
    // On path v0(input)--v1--v2(output), both focused correction sets are
    // correct and contain no inputs. Placing v0 and v1 together is the sole
    // violation: g(v0) contains v1 in the same layer.
    let (graph, v) = open(3, 5);
    let c = GFlowCertificate {
        layers: vec![vec![v[2]], vec![v[0], v[1]]],
        corrections: [
            (v[0], [v[1]].into_iter().collect()),
            (v[1], [v[2]].into_iter().collect()),
        ]
        .into_iter()
        .collect(),
    };
    assert_eq!(
        validate_gflow(&graph, &c, GFlowLimits::default()),
        Err(Error::InvalidGFlow)
    );
}
