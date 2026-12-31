// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Map reproducible programs to a path of five qubits, gate by gate and in whole blocks.
use geozx::{
    generate::RandomProgram,
    program::ProgramLimits,
    rewrite::Verification,
    routing::{CouplingLimits, CouplingMap, RoutingOptions, route_blocks},
    simplify::{Equivalence, check_equivalence},
};

fn main() -> geozx::Result<()> {
    let edges = [(0, 1), (1, 2), (2, 3), (3, 4)];
    let map = CouplingMap::new(5, &edges, CouplingLimits::default())?;
    // The proofs below need no matrices.
    let options = RoutingOptions {
        verification: Verification::NotRequested,
        ..Default::default()
    };
    println!("Hadamard  source  gate by gate  blocks  (CNOT)");
    for hadamard in [0.0, 0.1, 0.3] {
        let source = RandomProgram {
            qubits: 5,
            gates: 100,
            hadamard,
            t: 0.3,
            seed: 1,
        };
        let source = source.generate(ProgramLimits::default())?;
        let report = route_blocks(&source, &map, options)?;
        let result = &report.routing.program;
        assert_eq!(
            check_equivalence(&source, result, 1 << 24)?,
            Equivalence::Equal
        );
        let counts = [source.cnot_count(), report.cnot_routed, result.cnot_count()];
        println!(
            "{hadamard:8} {:7} {:13} {:7}",
            counts[0], counts[1], counts[2]
        );
    }
    Ok(())
}
