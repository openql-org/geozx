// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{graphlike::GraphLike, pauli_flow::*, *};
use std::collections::BTreeMap;
const LABELS: [Measurement; 6] = [
    Measurement::Xy,
    Measurement::Xz,
    Measurement::Yz,
    Measurement::X,
    Measurement::Y,
    Measurement::Z,
];
fn open(
    n: usize,
    mask: usize,
    input: usize,
    output: usize,
) -> (GraphLike, Vec<NodeId>, Vec<usize>) {
    let mut graph = Graph::default();
    let site = graph.space().standard_site().unwrap();
    let ids: Vec<_> = (0..n)
        .map(|i| {
            graph
                .add_node(
                    NodeKind::ZSpider,
                    site,
                    Some(RationalPhase::new(i as i128, 2).unwrap()),
                )
                .unwrap()
        })
        .collect();
    let mut adjacency = vec![0usize; n];
    let mut bit = 0;
    for a in 0..n {
        for b in a + 1..n {
            if mask & (1 << bit) != 0 {
                graph.add_edge(ids[a], ids[b], EdgeKind::Hadamard).unwrap();
                adjacency[a] |= 1 << b;
                adjacency[b] |= 1 << a;
            }
            bit += 1;
        }
    }
    let mut inputs = vec![];
    let mut outputs = vec![];
    for (i, &id) in ids.iter().enumerate() {
        if (input | output) & (1 << i) == 0 {
            continue;
        }
        let boundary = graph.add_node(NodeKind::Boundary, site, None).unwrap();
        if i % 2 == 0 {
            graph.add_edge(boundary, id, EdgeKind::Plain).unwrap();
        } else {
            graph.add_edge(id, boundary, EdgeKind::Plain).unwrap();
        }
        if input & (1 << i) != 0 {
            inputs.push(boundary);
        } else {
            outputs.push(boundary);
        }
    }
    graph.set_boundaries(inputs, outputs).unwrap();
    (GraphLike::new(graph).unwrap(), ids, adjacency)
}
// Independent Pauli commutation tables: mask 1=X, 2=Z, 3=Y.
fn local_allowed(label: Measurement, mask: usize) -> bool {
    match label {
        Measurement::Xy => mask == 2,
        Measurement::Xz => mask == 3,
        Measurement::Yz => mask == 1,
        Measurement::X => [2, 3].contains(&mask),
        Measurement::Y => [1, 2].contains(&mask),
        Measurement::Z => [1, 3].contains(&mask),
    }
}
fn harmless(label: Measurement, mask: usize) -> bool {
    mask == 0
        || match label {
            Measurement::X => mask == 1,
            Measurement::Y => mask == 3,
            Measurement::Z => mask == 2,
            _ => false,
        }
}
fn valid_set(
    u: usize,
    set: usize,
    adj: &[usize],
    input: usize,
    labels: &[Measurement],
    ranks: &[usize],
) -> bool {
    if set & input != 0 {
        return false;
    }
    let pauli = |v: usize| ((set >> v) & 1) | ((((adj[v] & set).count_ones() as usize) & 1) << 1);
    local_allowed(labels[u], pauli(u))
        && (0..adj.len()).all(|v| v == u || ranks[v] < ranks[u] || harmless(labels[v], pauli(v)))
}
fn permutations(values: &mut [usize], at: usize, result: &mut Vec<Vec<usize>>) {
    if at == values.len() {
        result.push(values.to_vec());
        return;
    }
    for i in at..values.len() {
        values.swap(at, i);
        permutations(values, at + 1, result);
        values.swap(at, i);
    }
}
fn brute(adj: &[usize], input: usize, output: usize, labels: &[Measurement]) -> bool {
    let n = adj.len();
    let mut orders = vec![];
    let mut measured: Vec<_> = (0..n).filter(|i| output & (1 << i) == 0).collect();
    permutations(&mut measured, 0, &mut orders);
    orders.iter().any(|order| {
        let mut ranks = vec![0; n];
        for (i, &u) in order.iter().enumerate() {
            ranks[u] = i + 1;
        }
        order
            .iter()
            .all(|&u| (0..1 << n).any(|set| valid_set(u, set, adj, input, labels, &ranks)))
    })
}
fn label_map(
    ids: &[NodeId],
    labels: &[Measurement],
    output: usize,
) -> BTreeMap<NodeId, Measurement> {
    ids.iter()
        .enumerate()
        .filter(|(i, _)| output & (1 << i) == 0)
        .map(|(i, &id)| (id, labels[i]))
        .collect()
}
#[test]
fn finder_matches_permutations_and_correction_subsets_for_all_small_labelled_graphs() {
    for n in 0usize..=3 {
        for mask in 0..1 << (n * (n.saturating_sub(1)) / 2) {
            for input in [0, usize::from(n > 0)] {
                for output in [0, if n > 0 { 1 << (n - 1) } else { 0 }] {
                    if input & output != 0 {
                        continue;
                    }
                    let (graph, ids, adj) = open(n, mask, input, output);
                    for mut encoding in 0..6usize.pow(n as u32) {
                        let labels: Vec<_> = (0..n)
                            .map(|_| {
                                let label = LABELS[encoding % 6];
                                encoding /= 6;
                                label
                            })
                            .collect();
                        if (0..n).any(|i| {
                            input & (1 << i) != 0
                                && !matches!(
                                    labels[i],
                                    Measurement::Xy | Measurement::X | Measurement::Y
                                )
                        }) {
                            continue;
                        }
                        let map = label_map(&ids, &labels, output);
                        let found =
                            find_pauli_flow(&graph, &map, PauliFlowLimits::default()).unwrap();
                        assert_eq!(
                            matches!(found, PauliFlowSearch::Found(_)),
                            brute(&adj, input, output, &labels),
                            "n={n} edges={mask} I={input} O={output} labels={labels:?}"
                        );
                        if let PauliFlowSearch::Found(cert) = found {
                            validate_pauli_flow(&graph, &map, &cert, PauliFlowLimits::default())
                                .unwrap();
                        }
                    }
                }
            }
        }
    }
}
#[test]
fn validator_matches_commutation_tables_for_local_and_nonfuture_corrections() {
    for mask in 0..8 {
        let (graph, ids, adj) = open(3, mask, 0, 4);
        for a in LABELS {
            for b in LABELS {
                let labels = [a, b, Measurement::Xy];
                let map = label_map(&ids, &labels, 4);
                for ranks in [[1, 1, 0], [1, 2, 0], [2, 1, 0]] {
                    let mut layers = vec![vec![ids[2]]];
                    for rank in 1..=*ranks.iter().max().unwrap() {
                        layers.push(
                            (0..2)
                                .filter(|&i| ranks[i] == rank)
                                .map(|i| ids[i])
                                .collect(),
                        );
                    }
                    for x in 0..8 {
                        for y in 0..8 {
                            let corrections = [x, y]
                                .iter()
                                .enumerate()
                                .map(|(i, &set)| {
                                    (
                                        ids[i],
                                        (0..3)
                                            .filter(|v| set & (1 << v) != 0)
                                            .map(|v| ids[v])
                                            .collect(),
                                    )
                                })
                                .collect();
                            let cert = PauliFlowCertificate {
                                layers: layers.clone(),
                                corrections,
                            };
                            let expected = valid_set(0, x, &adj, 0, &labels, &ranks)
                                && valid_set(1, y, &adj, 0, &labels, &ranks);
                            assert_eq!(
                                validate_pauli_flow(
                                    &graph,
                                    &map,
                                    &cert,
                                    PauliFlowLimits::default()
                                )
                                .is_ok(),
                                expected,
                                "edges={mask}, labels={labels:?}, sets={x},{y}, ranks={ranks:?}"
                            );
                        }
                    }
                }
            }
        }
    }
}
#[test]
fn pauli_measurements_extend_xy_flow_and_plane_only_labels_recover_gflow() {
    let (graph, ids, _) = open(1, 0, 0, 0);
    let labels = [(ids[0], Measurement::Y)].into_iter().collect();
    assert!(matches!(
        geozx::gflow::find_gflow(&graph, geozx::gflow::GFlowLimits::default()).unwrap(),
        geozx::gflow::GFlowSearch::NoFlow { .. }
    ));
    let PauliFlowSearch::Found(cert) =
        find_pauli_flow(&graph, &labels, PauliFlowLimits::default()).unwrap()
    else {
        panic!("isolated Y is correctable by X");
    };
    assert_eq!(cert.corrections[&ids[0]], [ids[0]].into_iter().collect());
    for mask in 0..64 {
        let (graph, ids, _) = open(4, mask, 1, 8);
        let labels = label_map(&ids, &[Measurement::Xy; 4], 8);
        let xy = geozx::gflow::find_gflow(&graph, geozx::gflow::GFlowLimits::default()).unwrap();
        let pauli = find_pauli_flow(&graph, &labels, PauliFlowLimits::default()).unwrap();
        assert_eq!(
            matches!(xy, geozx::gflow::GFlowSearch::Found(_)),
            matches!(pauli, PauliFlowSearch::Found(_))
        );
        if let geozx::gflow::GFlowSearch::Found(cert) = xy {
            validate_pauli_flow(
                &graph,
                &labels,
                &PauliFlowCertificate {
                    layers: cert.layers,
                    corrections: cert.corrections,
                },
                PauliFlowLimits::default(),
            )
            .unwrap();
        }
    }
    for (n, d, label) in [
        (0, 1, Measurement::X),
        (1, 1, Measurement::X),
        (1, 2, Measurement::Y),
        (3, 2, Measurement::Y),
        (1, 3, Measurement::Xy),
    ] {
        assert_eq!(
            Measurement::from_xy_phase(RationalPhase::new(n, d).unwrap()),
            label
        );
    }
    let (graph, ids, _) = open(4, 0, 1, 8);
    let labels = xy_measurements(&graph, PauliFlowLimits::default()).unwrap();
    assert_eq!(
        labels,
        [
            (ids[0], Measurement::X),
            (ids[1], Measurement::Y),
            (ids[2], Measurement::X)
        ]
        .into_iter()
        .collect()
    );
}
#[test]
fn malformed_domains_certificates_and_resource_limits_are_distinct() {
    let (graph, ids, _) = open(2, 1, 1, 2);
    let labels = [(ids[0], Measurement::Xy)].into_iter().collect();
    let PauliFlowSearch::Found(cert) =
        find_pauli_flow(&graph, &labels, PauliFlowLimits::default()).unwrap()
    else {
        panic!();
    };
    let unknown = graph.graph().inputs()[0];
    for labels in [
        BTreeMap::new(),
        [(ids[1], Measurement::X)].into_iter().collect(),
        [(unknown, Measurement::X)].into_iter().collect(),
        [(ids[0], Measurement::Z)].into_iter().collect(),
    ] {
        assert_eq!(
            find_pauli_flow(&graph, &labels, PauliFlowLimits::default()),
            Err(Error::InvalidMeasurementLabels)
        );
    }
    let mut invalid = vec![];
    let mut c = cert.clone();
    c.layers.push(vec![]);
    invalid.push(c);
    let mut c = cert.clone();
    c.layers[1].push(ids[0]);
    invalid.push(c);
    let mut c = cert.clone();
    c.layers.clear();
    invalid.push(c);
    let mut c = cert.clone();
    c.layers[1][0] = unknown;
    invalid.push(c);
    let mut c = cert.clone();
    c.layers.swap(0, 1);
    invalid.push(c);
    let mut c = cert.clone();
    c.corrections.clear();
    invalid.push(c);
    let mut c = cert.clone();
    let set = c.corrections.remove(&ids[0]).unwrap();
    c.corrections.insert(ids[1], set);
    invalid.push(c);
    let mut c = cert.clone();
    c.corrections.get_mut(&ids[0]).unwrap().insert(ids[0]);
    invalid.push(c);
    let mut c = cert.clone();
    c.corrections.get_mut(&ids[0]).unwrap().insert(unknown);
    invalid.push(c);
    let mut c = cert.clone();
    c.layers.extend([vec![], vec![]]);
    invalid.push(c);
    // With an X-labelled input, adding the input to its own set preserves all
    // local/order/parity conditions. Only input exclusion must reject it.
    let x_labels = [(ids[0], Measurement::X)].into_iter().collect();
    let mut input_correction = cert.clone();
    input_correction
        .corrections
        .get_mut(&ids[0])
        .unwrap()
        .insert(ids[0]);
    assert_eq!(
        validate_pauli_flow(
            &graph,
            &x_labels,
            &input_correction,
            PauliFlowLimits::default()
        ),
        Err(Error::InvalidPauliFlow)
    );
    for c in invalid {
        assert_eq!(
            validate_pauli_flow(&graph, &labels, &c, PauliFlowLimits::default()),
            Err(Error::InvalidPauliFlow)
        );
    }
    for max_work in 0..150 {
        let limits = PauliFlowLimits {
            max_vertices: 2,
            max_work,
        };
        for result in [
            find_pauli_flow(&graph, &labels, limits).map(|_| ()),
            validate_pauli_flow(&graph, &labels, &cert, limits),
            xy_measurements(&graph, limits).map(|_| ()),
        ] {
            assert!(result.is_ok() || result == Err(Error::PauliFlowLimit(Some("max_work"))));
        }
    }
    let limits = PauliFlowLimits {
        max_vertices: 1,
        ..PauliFlowLimits::default()
    };
    assert_eq!(
        find_pauli_flow(&graph, &labels, limits),
        Err(Error::PauliFlowLimit(Some("max_vertices")))
    );
    assert_eq!(
        validate_pauli_flow(&graph, &labels, &cert, limits),
        Err(Error::PauliFlowLimit(Some("max_vertices")))
    );
    assert_eq!(
        xy_measurements(&graph, limits),
        Err(Error::PauliFlowLimit(Some("max_vertices")))
    );
    let (graph, ids, _) = open(1, 0, 0, 0);
    assert_eq!(
        find_pauli_flow(
            &graph,
            &[(ids[0], Measurement::X)].into_iter().collect(),
            PauliFlowLimits::default()
        )
        .unwrap(),
        PauliFlowSearch::NoFlow { blocked: ids }
    );
}
