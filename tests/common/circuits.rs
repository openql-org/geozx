// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use geozx::*;
#[derive(Clone, Copy)]
pub enum Gate {
    H(usize),
    T(usize),
    Td(usize),
    Cx(usize, usize),
}
pub fn identity(n: usize) -> Graph {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let mut inputs = vec![];
    let mut outputs = vec![];
    for _ in 0..n {
        let i = g.add_node(NodeKind::Boundary, p, None).unwrap();
        let o = g.add_node(NodeKind::Boundary, p, None).unwrap();
        g.add_edge(i, o, EdgeKind::Plain).unwrap();
        inputs.push(i);
        outputs.push(o);
    }
    g.set_boundaries(inputs, outputs).unwrap();
    g
}
pub fn gate(n: usize, gate: Gate) -> Graph {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let mut inputs = vec![];
    let mut outputs = vec![];
    let mut insert = std::collections::BTreeMap::new();
    match gate {
        Gate::H(q) => {
            insert.insert(q, g.add_node(NodeKind::Hadamard, p, None).unwrap());
        }
        Gate::T(q) | Gate::Td(q) => {
            let a = if matches!(gate, Gate::T(_)) { 1 } else { 7 };
            insert.insert(
                q,
                g.add_node(
                    NodeKind::ZSpider,
                    p,
                    Some(RationalPhase::new(a, 4).unwrap()),
                )
                .unwrap(),
            );
        }
        Gate::Cx(c, t) => {
            let z = g
                .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
                .unwrap();
            let x = g
                .add_node(NodeKind::XSpider, p, Some(RationalPhase::ZERO))
                .unwrap();
            g.add_edge(z, x, EdgeKind::Plain).unwrap();
            insert.insert(c, z);
            insert.insert(t, x);
            g.multiply_scalar(Cyclotomic8::new([0, 1, 0, -1], 0))
                .unwrap();
        }
    }
    for q in 0..n {
        let i = g.add_node(NodeKind::Boundary, p, None).unwrap();
        let o = g.add_node(NodeKind::Boundary, p, None).unwrap();
        if let Some(&v) = insert.get(&q) {
            g.add_edge(i, v, EdgeKind::Plain).unwrap();
            g.add_edge(v, o, EdgeKind::Plain).unwrap();
        } else {
            g.add_edge(i, o, EdgeKind::Plain).unwrap();
        }
        inputs.push(i);
        outputs.push(o);
    }
    g.set_boundaries(inputs, outputs).unwrap();
    g
}
pub fn toffoli() -> Graph {
    use Gate::*;
    let sequence = [
        H(2),
        Cx(1, 2),
        Td(2),
        Cx(0, 2),
        T(2),
        Cx(1, 2),
        Td(2),
        Cx(0, 2),
        T(1),
        T(2),
        H(2),
        Cx(0, 1),
        T(0),
        Td(1),
        Cx(0, 1),
    ];
    let mut g = identity(3);
    for op in sequence {
        g = gate(3, op).compose(&g).unwrap();
    }
    g
}
