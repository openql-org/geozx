// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Route a CNOT between distant wires of an undirected and a directed coupling graph.
use geozx::{
    RationalPhase, Result,
    circuit::Gate,
    program::{Program, ProgramLimits},
    routing::{CouplingLimits, CouplingMap, RoutingOptions, route},
};
fn main() -> Result<()> {
    let source = Program::new(
        3,
        vec![
            Gate::H(0),
            Gate::ZPhase {
                qubit: 0,
                phase: RationalPhase::new(1, 4)?,
            },
            Gate::Cnot {
                control: 0,
                target: 2,
            },
        ],
        ProgramLimits::default(),
    )?;
    for (name, map) in [
        (
            "undirected",
            CouplingMap::new(3, &[(0, 1), (1, 2)], CouplingLimits::default())?,
        ),
        (
            "directed",
            CouplingMap::new_directed(3, &[(1, 0), (2, 1)], CouplingLimits::default())?,
        ),
    ] {
        let report = route(&source, &map, RoutingOptions::default())?;
        for gate in report.program.gates() {
            if let Gate::Cnot { control, target } = *gate {
                assert!(map.allows(control, target));
            }
        }
        println!(
            "{name}: CNOTs {} -> {}; SWAPs {}; direction reversals {}; added H gates {}.",
            report.cnot_before,
            report.cnot_after,
            report.swaps,
            report.direction_reversals,
            report.added_hadamards
        );
        println!(
            "Complete scalar-sensitive equality: {:?}; logical wire order restored.",
            report.verification_basis
        );
    }
    Ok(())
}
