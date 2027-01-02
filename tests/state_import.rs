// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{spectrum::*, *};
fn rank(mut rows: Vec<Vec<i128>>) -> usize {
    let columns = rows.first().map_or(0, Vec::len);
    let mut rank = 0;
    for c in 0..columns {
        let Some(pivot) = (rank..rows.len()).find(|&r| rows[r][c] != 0) else {
            continue;
        };
        rows.swap(rank, pivot);
        for r in rank + 1..rows.len() {
            let (a, b) = (rows[rank][c], rows[r][c]);
            if b != 0 {
                for j in c..columns {
                    rows[r][j] = rows[r][j] * a - rows[rank][j] * b;
                }
            }
        }
        rank += 1;
        if rank == rows.len() {
            break;
        }
    }
    rank
}
#[test]
fn graph_import_matches_independent_integer_flattening_ranks_with_copied_outputs() {
    for m in 1usize..=3 {
        for copies in 0..1usize << m {
            for edges in 0..1usize << (m * (m - 1) / 2) {
                let mut graph = Graph::default();
                let site = graph.space().standard_site().unwrap();
                let core: Vec<_> = (0..m)
                    .map(|_| {
                        graph
                            .add_node(NodeKind::ZSpider, site, Some(RationalPhase::ZERO))
                            .unwrap()
                    })
                    .collect();
                let mut outputs = vec![];
                let mut groups = vec![];
                for (g, &node) in core.iter().enumerate() {
                    for _ in 0..if copies & (1 << g) == 0 { 1 } else { 2 } {
                        let b = graph.add_node(NodeKind::Boundary, site, None).unwrap();
                        graph.add_edge(node, b, EdgeKind::Plain).unwrap();
                        outputs.push(b);
                        groups.push(g);
                    }
                }
                let mut bit = 0;
                for a in 0..m {
                    for b in a + 1..m {
                        if edges & (1 << bit) != 0 {
                            graph
                                .add_edge(core[a], core[b], EdgeKind::Hadamard)
                                .unwrap();
                        }
                        bit += 1;
                    }
                }
                graph.set_boundaries(vec![], outputs).unwrap();
                let state = CutState::from_graph(&graph, RankLimits::default()).unwrap();
                assert_eq!(state.factors(), groups.len());
                for cut in 0..1usize << groups.len() {
                    let side: Vec<_> = (0..groups.len()).map(|i| cut & (1 << i) != 0).collect();
                    let left = side.iter().filter(|&&v| v).count();
                    let right = groups.len() - left;
                    let mut matrix = vec![vec![0i128; 1 << right]; 1 << left];
                    for bits in 0..1usize << groups.len() {
                        let mut logical = vec![None; m];
                        let mut valid = true;
                        let (mut a, mut b) = (0, 0);
                        for i in 0..groups.len() {
                            let v = (bits >> (groups.len() - 1 - i)) & 1;
                            if logical[groups[i]].is_some_and(|old| old != v) {
                                valid = false;
                            }
                            logical[groups[i]] = Some(v);
                            if side[i] {
                                a = 2 * a + v;
                            } else {
                                b = 2 * b + v;
                            }
                        }
                        if !valid {
                            continue;
                        }
                        let mut sign = 0;
                        let mut bit = 0;
                        for i in 0..m {
                            for j in i + 1..m {
                                if edges & (1 << bit) != 0 {
                                    sign ^= logical[i].unwrap() & logical[j].unwrap();
                                }
                                bit += 1;
                            }
                        }
                        matrix[a][b] = if sign == 0 { 1 } else { -1 };
                    }
                    let rank = rank(matrix);
                    assert!(rank.is_power_of_two());
                    assert_eq!(
                        state.log2_cut_rank(&side, RankLimits::default()).unwrap(),
                        rank.ilog2() as usize
                    );
                }
            }
        }
    }
}
#[test]
fn graph_import_checks_domains_budgets_scalars_and_local_nonzero_components() {
    let mut graph = Graph::default();
    let site = graph.space().standard_site().unwrap();
    let z = graph
        .add_node(
            NodeKind::ZSpider,
            site,
            Some(RationalPhase::new(1, 3).unwrap()),
        )
        .unwrap();
    let out = graph.add_node(NodeKind::Boundary, site, None).unwrap();
    graph.add_edge(z, out, EdgeKind::Plain).unwrap();
    graph.set_boundaries(vec![], vec![out]).unwrap();
    assert_eq!(
        CutState::from_graph(&graph, RankLimits::default())
            .unwrap()
            .log2_cut_rank(&[true], RankLimits::default())
            .unwrap(),
        0
    );
    for (limits, name) in [
        (
            RankLimits {
                max_entries: 0,
                max_work: 100,
            },
            "max_entries",
        ),
        (
            RankLimits {
                max_entries: 100,
                max_work: 0,
            },
            "max_work",
        ),
    ] {
        assert!(matches!(
            CutState::from_graph(&graph, limits),
            Err(Error::RankLimit(Some(n))) if n == name
        ));
    }
    let mut input = graph.clone();
    input.set_boundaries(vec![out], vec![]).unwrap();
    assert!(matches!(
        CutState::from_graph(&input, Default::default()),
        Err(Error::InvalidGraphState)
    ));
    let mut zero = graph.clone();
    zero.multiply_scalar(Cyclotomic8::ZERO).unwrap();
    assert!(matches!(
        CutState::from_graph(&zero, Default::default()),
        Err(Error::InvalidGraphState)
    ));
    let mut x = Graph::default();
    let node = x
        .add_node(NodeKind::XSpider, site, Some(RationalPhase::ZERO))
        .unwrap();
    let b = x.add_node(NodeKind::Boundary, site, None).unwrap();
    x.add_edge(node, b, EdgeKind::Plain).unwrap();
    x.set_boundaries(vec![], vec![b]).unwrap();
    assert!(matches!(
        CutState::from_graph(&x, Default::default()),
        Err(Error::InvalidGraphState)
    ));
    for phase in [RationalPhase::ZERO, RationalPhase::new(1, 1).unwrap()] {
        let mut scalar = Graph::default();
        scalar
            .add_node(NodeKind::ZSpider, site, Some(phase))
            .unwrap();
        let result = CutState::from_graph(&scalar, Default::default());
        // The scalars are 2 and 0, and only the first one is a state.
        let expected = (phase != RationalPhase::ZERO).then_some(Error::InvalidGraphState);
        assert_eq!(result.err(), expected);
    }
    let mut hidden = graph.clone();
    let leaf = hidden
        .add_node(NodeKind::ZSpider, site, Some(RationalPhase::ZERO))
        .unwrap();
    hidden.add_edge(z, leaf, EdgeKind::Hadamard).unwrap();
    assert!(matches!(
        CutState::from_graph(&hidden, Default::default()),
        Err(Error::InvalidGraphState)
    ));
    // Two identical normalized H incidences cancel their phase interaction.
    hidden.add_edge(z, leaf, EdgeKind::Hadamard).unwrap();
    assert!(CutState::from_graph(&hidden, Default::default()).is_ok());
    hidden.add_edge(leaf, leaf, EdgeKind::Hadamard).unwrap();
    assert!(matches!(
        CutState::from_graph(&hidden, Default::default()),
        Err(Error::InvalidGraphState)
    ));
    // A degree-two H box connected back to itself has trace H = 0.
    let mut h = Graph::default();
    let v = h.add_node(NodeKind::Hadamard, site, None).unwrap();
    h.add_edge(v, v, EdgeKind::Plain).unwrap();
    assert!(matches!(
        CutState::from_graph(&h, Default::default()),
        Err(Error::InvalidGraphState)
    ));
    let mut identity = Graph::default();
    let v = identity.add_node(NodeKind::Identity, site, None).unwrap();
    identity.add_edge(v, v, EdgeKind::Plain).unwrap();
    assert_eq!(
        CutState::from_graph(&identity, Default::default())
            .unwrap()
            .factors(),
        0
    );
    assert_eq!(
        PlacedState::from_graph(&graph, Default::default())
            .unwrap()
            .sites(),
        &[site]
    );
}

#[test]
fn observed_self_interactions_and_arbitrary_local_phases_preserve_cut_rank() {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let z = g
        .add_node(
            NodeKind::ZSpider,
            p,
            Some(RationalPhase::new(1, i128::MAX / 2).unwrap()),
        )
        .unwrap();
    let w = g
        .add_node(
            NodeKind::ZSpider,
            p,
            Some(RationalPhase::new(1, i128::MAX / 2 - 1).unwrap()),
        )
        .unwrap();
    let b = g.add_node(NodeKind::Boundary, p, None).unwrap();
    g.add_edge(z, w, EdgeKind::Plain).unwrap();
    g.add_edge(w, b, EdgeKind::Plain).unwrap();
    g.add_edge(z, z, EdgeKind::Hadamard).unwrap();
    g.set_boundaries(vec![], vec![b]).unwrap();
    let state = CutState::from_graph(&g, Default::default()).unwrap();
    assert_eq!(state.log2_cut_rank(&[true], Default::default()).unwrap(), 0);
}
