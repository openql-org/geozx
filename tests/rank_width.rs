// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{
    BinaryMatrix, EdgeKind, Error, Graph, NodeId, NodeKind, RankLimits, RationalPhase,
    circuit::Gate, generate::RandomProgram, program::ProgramLimits, rank_width::*,
};
use std::collections::BTreeSet;

fn graph(n: usize, edges: &[(usize, usize)]) -> (Graph, Vec<NodeId>) {
    let mut g = Graph::default();
    let site = g.space().standard_site().unwrap();
    let zero = Some(RationalPhase::ZERO);
    let ids: Vec<_> = (0..n)
        .map(|_| g.add_node(NodeKind::ZSpider, site, zero).unwrap())
        .collect();
    for &(a, b) in edges {
        g.add_edge(ids[a], ids[b], EdgeKind::Hadamard).unwrap();
    }
    (g, ids)
}
/// Definition: rank each cut with the public binary matrix.
fn width(tree: &RankTree, g: &Graph) -> usize {
    let all = tree.leaves();
    let inside: BTreeSet<_> = all.iter().copied().collect();
    fn cuts(tree: &RankTree, out: &mut Vec<Vec<NodeId>>) {
        out.push(tree.leaves());
        if let RankTree::Join(a, b) = tree {
            cuts(a, out);
            cuts(b, out);
        }
    }
    let mut sets = vec![];
    cuts(tree, &mut sets);
    let rank = |part: &Vec<NodeId>| {
        let rest: Vec<_> = inside.iter().filter(|id| !part.contains(id)).collect();
        let mut data = vec![];
        for &a in part {
            for &&b in &rest {
                let joins = |e: &geozx::EdgeId| {
                    let ends = g.edge(*e).unwrap().endpoints;
                    ends == [a, b] || ends == [b, a]
                };
                data.push((g.edges().filter(|(id, _)| joins(id)).count() % 2) as u8);
            }
        }
        let limits = RankLimits::default();
        let matrix = BinaryMatrix::new(part.len(), rest.len(), data, limits).unwrap();
        matrix.rank(limits).unwrap()
    };
    sets.iter().map(rank).max().unwrap()
}
#[test]
fn searches_reach_the_known_rank_width_of_small_families() {
    let path: Vec<_> = (0..11).map(|k| (k, k + 1)).collect();
    let cycle: Vec<_> = (0..12).map(|k| (k, (k + 1) % 12)).collect();
    let complete: Vec<_> = (0..12).flat_map(|a| (0..a).map(move |b| (a, b))).collect();
    let at = |r: usize, c: usize| 4 * r + c;
    let mut grid = vec![];
    for r in 0..4 {
        for c in 0..3 {
            grid.extend([(at(r, c), at(r, c + 1)), (at(c, r), at(c + 1, r))]);
        }
    }
    // Distance-hereditary graphs have width 1, long cycles 2, and k by k grids k - 1.
    for (n, edges, expected) in [
        (12, path, 1),
        (12, complete, 1),
        (12, cycle, 2),
        (16, grid, 3),
    ] {
        let (g, ids) = graph(n, &edges);
        let initial = RankTree::balanced(&ids).unwrap();
        let report = anneal_rank_width(&g, &initial, RankAnnealingOptions::default()).unwrap();
        assert_eq!(report.width, expected);
        assert!(report.initial_width >= expected && report.accepted > 0);
        assert_eq!(width(&report.tree, &g), expected);
        assert_eq!(report.initial_width, width(&initial, &g));
        let leaves: BTreeSet<_> = report.tree.leaves().into_iter().collect();
        assert_eq!(leaves, ids.iter().copied().collect());
    }
}
#[test]
fn widths_count_edges_modulo_two_and_follow_the_definition() {
    // Both edges a-b cancel, and self-loops cross no cut.
    let (g, ids) = graph(3, &[(0, 1), (1, 0), (0, 0), (1, 2)]);
    let pair = RankTree::join(RankTree::Leaf(ids[0]), RankTree::Leaf(ids[1]));
    let tree = RankTree::join(pair.clone(), RankTree::Leaf(ids[2]));
    assert_eq!(tree.width(&g, 1000), Ok(1));
    let (g, ids) = graph(2, &[(0, 1), (0, 1)]);
    let tree = RankTree::balanced(&ids).unwrap();
    assert_eq!(tree.width(&g, 1000), Ok(0));
    // 70 vertices need two machine words per row.
    let edges: Vec<_> = (0..200)
        .map(|k| (k * 37 % 70, (k * k + 3 * k + 1) % 70))
        .collect();
    let (g, ids) = graph(70, &edges);
    let tree = RankTree::balanced(&ids).unwrap();
    assert_eq!(tree.width(&g, 1_000_000), Ok(width(&tree, &g)));
    let options = RankAnnealingOptions {
        iterations: 300,
        ..Default::default()
    };
    let a = anneal_rank_width(&g, &tree, options).unwrap();
    assert_eq!(a, anneal_rank_width(&g, &tree, options).unwrap());
    assert_eq!(a.width, width(&a.tree, &g));
}
#[test]
fn invalid_trees_settings_and_budgets_are_rejected() {
    let (g, ids) = graph(3, &[(0, 1), (1, 2)]);
    assert_eq!(RankTree::balanced(&[]), Err(Error::InvalidCut));
    let tree = |list: &[NodeId]| RankTree::balanced(list).unwrap();
    assert_eq!(tree(&ids[..2]).width(&g, 1000), Err(Error::InvalidCut));
    let repeated = tree(&[ids[0], ids[1], ids[1], ids[2]]);
    assert_eq!(repeated.width(&g, 1000), Err(Error::InvalidCut));
    let (_, more) = graph(4, &[]);
    assert_eq!(tree(&more).width(&g, 1000), Err(Error::UnknownNode));
    let enough = (0..).find(|&w| tree(&ids).width(&g, w).is_ok()).unwrap();
    for work in 0..enough {
        assert_eq!(
            tree(&ids).width(&g, work),
            Err(Error::RankLimit(Some("max_work")))
        );
    }
    let base = RankAnnealingOptions::default();
    for options in [
        RankAnnealingOptions {
            initial_temperature: 0.,
            ..base
        },
        RankAnnealingOptions {
            minimum_temperature: f64::NAN,
            ..base
        },
        RankAnnealingOptions {
            cooling: 1.5,
            ..base
        },
    ] {
        let result = anneal_rank_width(&g, &tree(&ids), options);
        assert_eq!(result, Err(Error::InvalidAnnealingSettings));
    }
    let options = RankAnnealingOptions {
        max_work: enough + 5,
        ..base
    };
    assert_eq!(
        anneal_rank_width(&g, &tree(&ids), options),
        Err(Error::RankLimit(Some("max_work")))
    );
}
#[test]
fn random_programs_are_reproducible_and_follow_their_probabilities() {
    let limits = ProgramLimits::default();
    let base = RandomProgram {
        qubits: 5,
        gates: 10_000,
        hadamard: 0.25,
        t: 0.25,
        seed: 7,
    };
    let program = base.generate(limits).unwrap();
    assert_eq!(program, base.generate(limits).unwrap());
    assert_ne!(
        program,
        RandomProgram { seed: 8, ..base }.generate(limits).unwrap()
    );
    let count = |f: fn(&Gate) -> bool| program.gates().iter().filter(|g| f(g)).count();
    // Five standard deviations of a binomial count are below 250.
    assert!(count(|g| matches!(g, Gate::H(_))).abs_diff(2500) < 250);
    assert!(program.t_count().unwrap().abs_diff(2500) < 250);
    assert!(program.cnot_count().abs_diff(5000) < 250);
    let one = RandomProgram {
        qubits: 1,
        hadamard: 0.5,
        t: 0.5,
        ..base
    };
    assert_eq!(one.generate(limits).unwrap().cnot_count(), 0);
    for (options, error) in [
        (RandomProgram { qubits: 1, ..base }, Error::InvalidProgram),
        (RandomProgram { t: 0.9, ..base }, Error::InvalidProgram),
        (RandomProgram { t: -0.1, ..base }, Error::InvalidProgram),
        (
            RandomProgram {
                hadamard: f64::NAN,
                ..base
            },
            Error::InvalidProgram,
        ),
        (
            RandomProgram { qubits: 65, ..base },
            Error::ProgramLimit(Some("max_qubits")),
        ),
        (
            RandomProgram {
                gates: 10_001,
                ..base
            },
            Error::ProgramLimit(Some("max_gates")),
        ),
        (RandomProgram { qubits: 0, ..one }, Error::InvalidQubit),
    ] {
        assert_eq!(options.generate(limits), Err(error));
    }
}
