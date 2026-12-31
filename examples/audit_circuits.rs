// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Normalize, reduce, and extract all QASM files in the given files and folders, and list the
//! stage and error code of each file. An error is a result here, and matrices are not compared:
//! cargo run --release --example audit_circuits -- FILE_OR_FOLDER...
use geozx::{
    diagram::DiagramLimits,
    extraction::{ExtractionOptions, extract},
    graphlike::{GraphLikeLimits, normalize},
    program::ProgramLimits,
    qasm::{QasmLimits, read_qasm2},
    rewrite::Verification,
    *,
};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};
fn collect(path: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    if path.is_dir() {
        let mut entries = fs::read_dir(path)?
            .map(|e| e.map(|x| x.path()))
            .collect::<std::io::Result<Vec<_>>>()?;
        entries.sort();
        for entry in entries {
            collect(&entry, out)?;
        }
    } else if path.extension().is_some_and(|e| e == "qasm") {
        out.push(path.to_owned());
    }
    Ok(())
}
fn pipeline(source: &str) -> std::result::Result<(), (&'static str, Error)> {
    let qasm = QasmLimits {
        max_bytes: 5_000_000,
        max_tokens: 2_000_000,
        program: ProgramLimits {
            max_qubits: 128,
            max_gates: 200_000,
        },
    };
    let program = read_qasm2(source, qasm).map_err(|e| ("program", e))?;
    let diagram = program
        .to_diagram(DiagramLimits {
            max_vertices: 500_000,
        })
        .map_err(|e| ("diagram", e))?;
    let graph = diagram.to_factored_graph().map_err(|e| ("factor", e))?;
    let mut graph = normalize(
        &graph,
        GraphLikeLimits {
            max_vertices: 4096,
            max_edges: 65536,
            max_steps: 100_000,
        },
        Verification::NotRequested,
    )
    .map_err(|e| ("normalize", e))?;
    graph
        .reduce(10_000, Verification::NotRequested)
        .map_err(|e| ("reduce", e))?;
    extract(
        &graph,
        ExtractionOptions {
            max_vertices: 4096,
            max_gates: 200_000,
            max_work: 100_000_000,
            verification: Verification::NotRequested,
        },
    )
    .map_err(|e| ("extract", e))?;
    Ok(())
}
fn main() -> std::result::Result<(), Box<dyn std::error::Error>> {
    let mut paths = vec![];
    for arg in std::env::args().skip(1) {
        collect(Path::new(&arg), &mut paths)?;
    }
    paths.sort();
    paths.dedup();
    let mut counts = BTreeMap::new();
    println!("file,stage,result");
    for path in &paths {
        let source = fs::read_to_string(path)?;
        let (stage, status) = match pipeline(&source) {
            Ok(()) => ("complete", "OK"),
            Err((stage, error)) => (stage, error.code()),
        };
        *counts.entry(format!("{stage}/{status}")).or_insert(0usize) += 1;
        println!(
            "\"{}\",{stage},{status}",
            path.display().to_string().replace('"', "\"\"")
        );
    }
    eprintln!(
        "Audited {} QASM files without a comparison of matrices.",
        paths.len()
    );
    for (kind, count) in counts {
        eprintln!("{kind}: {count}");
    }
    Ok(())
}
