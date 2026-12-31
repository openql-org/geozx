// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Measure the table of mean CNOT counts in docs/specifications/pauli-synthesis.md. An optional
//! argument replaces the number of circuits for each probability.
use geozx::{
    RationalPhase as P,
    circuit::Gate,
    optimization::optimize_local,
    pauli_synthesis::{PauliSynthesisOptions, synthesize_pauli_rotations},
    phase_teleportation::{TeleportationOptions, teleport_phases},
    program::{Program, ProgramLimits},
    rewrite::Verification,
    simplify::{Equivalence, check_equivalence},
};

#[path = "../tests/common/random.rs"]
mod random;
use random::Random;

const QUBITS: usize = 8;
const GATES: usize = 800;

/// T with the given probability in percent, and otherwise S, a quarter turn about X, or CNOT.
fn circuit(percent: usize, seed: u64) -> geozx::Result<Program> {
    let mut random = Random(seed);
    let (t, s) = (P::new(1, 4)?, P::new(1, 2)?);
    let mut gates = vec![];
    for _ in 0..GATES {
        let qubit = random.below(QUBITS);
        gates.push(if random.below(100) < percent {
            Gate::ZPhase { qubit, phase: t }
        } else {
            match random.below(3) {
                0 => Gate::ZPhase { qubit, phase: s },
                1 => Gate::XPhase { qubit, phase: s },
                _ => Gate::Cnot {
                    control: qubit,
                    target: (qubit + 1 + random.below(QUBITS - 1)) % QUBITS,
                },
            }
        });
    }
    Program::new(QUBITS, gates, ProgramLimits::default())
}

fn main() -> geozx::Result<()> {
    let circuits: u64 = std::env::args()
        .nth(1)
        .and_then(|n| n.parse().ok())
        .unwrap_or(5)
        .max(1);
    let limits = ProgramLimits::default();
    let teleportation = TeleportationOptions {
        verification: Verification::NotRequested,
        ..Default::default()
    };
    println!("T percent, local optimization, synthesis");
    for percent in [0, 3, 6, 9, 15, 30] {
        let mut counts = [0; 2];
        for seed in 0..circuits {
            let source = circuit(percent, seed)?;
            let local = optimize_local(&source, limits)?.program;
            let teleported = teleport_phases(&source, teleportation)?.program;
            let teleported = optimize_local(&teleported, limits)?.program;
            let options = PauliSynthesisOptions::default();
            let rotations = synthesize_pauli_rotations(&teleported, options)?.program;
            let rotations = optimize_local(&rotations, limits)?.program;
            for (count, program) in counts.iter_mut().zip([&local, &rotations]) {
                let relation = check_equivalence(&source, program, 1 << 30)?;
                assert_eq!(relation, Equivalence::Equal);
                *count += program.cnot_count();
            }
        }
        let mean = counts.map(|n| n as f64 / circuits as f64);
        println!("{percent:2} {:6.1} {:6.1}", mean[0], mean[1]);
    }
    Ok(())
}
