// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Three rounds of the parity check Z Z on two wires: stabilizers, detecting regions, and the
//! errors that they detect.
use geozx::{EdgeKind, EuclideanSpace, Graph, NodeKind, Port, RationalPhase, Result};
use geozx::{pauli::Pauli, pauli_web::PauliWebs};

fn main() -> Result<()> {
    let space = EuclideanSpace::new(0);
    let site = space.standard_site().unwrap();
    let mut graph = Graph::new(space);
    let zero = Some(RationalPhase::ZERO);
    let mut wires = vec![];
    for _ in 0..2 {
        wires.push(graph.add_node(NodeKind::Boundary, site, None)?);
    }
    let inputs = wires.clone();
    let mut edges = vec![];
    for _ in 0..3 {
        // An X spider with outcome 0 joins one Z spider on each wire.
        let check = graph.add_node(NodeKind::XSpider, site, zero)?;
        for wire in &mut wires {
            let spider = graph.add_node(NodeKind::ZSpider, site, zero)?;
            edges.push(graph.add_edge(*wire, spider, EdgeKind::Plain)?);
            graph.add_edge(spider, check, EdgeKind::Plain)?;
            *wire = spider;
        }
    }
    for wire in &mut wires {
        let output = graph.add_node(NodeKind::Boundary, site, None)?;
        graph.add_edge(*wire, output, EdgeKind::Plain)?;
        *wire = output;
    }
    graph.set_boundaries(inputs, wires)?;

    let webs = PauliWebs::new(&graph, 1 << 20)?;
    for web in webs.stabilizers() {
        println!("stabilizer {:?}", web.boundary);
    }
    assert_eq!(webs.detecting_regions().len(), 2);
    // Edge 2 is the first wire between rounds one and two.
    let flip = [(
        Port {
            edge: edges[2],
            end: 0,
        },
        Pauli::X,
    )];
    let phase = [(
        Port {
            edge: edges[2],
            end: 0,
        },
        Pauli::Z,
    )];
    println!("X error: regions {:?}", webs.syndrome(&flip)?);
    println!("Z error: moved to {:?}", webs.propagate(&phase)?);
    assert!(!webs.syndrome(&flip)?.is_empty() && webs.propagate(&flip)?.is_none());
    Ok(())
}
