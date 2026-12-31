// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Generate a random circuit, simplify it as a diagram, extract a circuit, prove both
//! equal, read one amplitude, and search for a rank decomposition.
use geozx::{
    generate::RandomProgram, interchange::*, program::ProgramLimits, rank_width::*,
    rewrite::Verification, simplify::*,
};

fn main() -> geozx::Result<()> {
    let limits = ProgramLimits::default();
    let circuit = RandomProgram {
        qubits: 8,
        gates: 150,
        hadamard: 0.2,
        t: 0.03,
        seed: 1337,
    }
    .generate(limits)?;
    let graph = circuit.to_graph()?;
    let options = SimplifyOptions {
        verification: Verification::NotRequested,
        ..Default::default()
    };
    let report = simplify(&graph, options)?;
    let simplified = report.graph.graph();
    println!(
        "{} nodes, {} edges -> {} nodes, {} edges; rules {:?}",
        graph.node_count(),
        graph.edge_count(),
        simplified.node_count(),
        simplified.edge_count(),
        report.rules
    );
    let extracted = extract_program(simplified, limits, options.max_work, options.verification)?;
    println!(
        "{} CNOT -> {} CNOT",
        circuit.cnot_count(),
        extracted.cnot_count()
    );
    let relation = check_equivalence(&circuit, &extracted, options.max_work)?;
    assert_eq!(relation, Equivalence::Equal);
    let zero = [false; 8];
    let entry = amplitude(&circuit, &zero, &zero, DecompositionLimits::default())?;
    println!("<0|U|0> = {:?} from {} terms", entry.value, entry.terms);
    let nodes: Vec<_> = simplified.nodes().map(|(id, _)| id).collect();
    let initial = RankTree::balanced(&nodes)?;
    let search = anneal_rank_width(simplified, &initial, RankAnnealingOptions::default())?;
    println!(
        "rank decomposition width {} -> {}",
        search.initial_width, search.width
    );
    let text = write_graph(simplified)?;
    assert_eq!(
        write_graph(&read_graph(&text, InterchangeLimits::default())?)?,
        text
    );
    println!("SVG drawing: {} bytes", write_svg(simplified)?.len());
    Ok(())
}
