// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::*;
use crate::{EdgeKind, EvaluationLimits, Graph, NodeKind, evaluate_reference};
use std::collections::BTreeMap;

fn star(center: P, phases: &[P], chain: bool) -> Graph {
    let mut g = Graph::default();
    let site = g.space().standard_site().unwrap();
    let mut add = |phase| g.add_node(NodeKind::ZSpider, site, Some(phase)).unwrap();
    let hub = add(center);
    let ends: Vec<_> = phases.iter().map(|&p| add(p)).collect();
    for &end in &ends {
        g.add_edge(hub, end, EdgeKind::Hadamard).unwrap();
    }
    if chain {
        for pair in ends.windows(2) {
            g.add_edge(pair[0], pair[1], EdgeKind::Hadamard).unwrap();
        }
    }
    g
}
fn net(graph: &Graph) -> Net {
    Net::new(graph, BTreeMap::new(), 1_000_000).unwrap()
}
#[test]
fn both_parities_of_every_cat_size_match_the_reference_sum() {
    // The reference evaluator sums the definition over every edge-end bit.
    let limits = EvaluationLimits {
        max_work: 1 << 30,
        max_edges: 64,
        ..Default::default()
    };
    for n in 3..=6 {
        for parity in 0..2 {
            for step in 0..4 {
                let phase = |k| P::new((1 + 2 * (k * step % 4)) as i128, 4).unwrap();
                let phases: Vec<_> = (0..n).map(phase).collect();
                let graph = star(P::new(parity, 1).unwrap(), &phases, n < 5);
                let expected = evaluate_reference(&graph, limits).unwrap().data()[0];
                let mut net = net(&graph);
                let (axel, cat) = net.find_cat().unwrap().unwrap();
                assert_eq!((axel, cat.len()), (0, n));
                let terms = net.split_cat(axel, &cat).unwrap();
                assert_eq!(terms.len(), if n < 5 { 2 } else { 3 });
                let mut sum = C::ZERO;
                for term in terms {
                    let value = term.value(&mut 1000).unwrap();
                    sum = sum.checked_add(value).unwrap();
                }
                assert_eq!(sum, expected, "{n} {parity} {step}");
            }
        }
    }
}
#[test]
fn fixing_one_variable_splits_the_sum() {
    let phase = P::new(1, 4).unwrap();
    let graph = star(phase, &[P::ZERO, phase, P::ZERO], true);
    let whole = net(&graph).value(&mut 1000).unwrap();
    let mut sum = C::ZERO;
    for bit in [false, true] {
        let mut term = net(&graph);
        term.fix(0, bit).unwrap();
        sum = sum.checked_add(term.value(&mut 1000).unwrap()).unwrap();
    }
    assert_eq!(sum, whole);
    let limits = EvaluationLimits::default();
    assert_eq!(whole, evaluate_reference(&graph, limits).unwrap().data()[0]);
}
