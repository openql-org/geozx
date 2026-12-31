// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Compare local optimization, circuit extraction, and synthesis from Pauli rotations on a
//! reproducible program with few T gates, and prove the results equal.
use geozx::{
    generate::RandomProgram,
    optimization::optimize_local,
    pauli_synthesis::{PauliSynthesisOptions, synthesize_pauli_rotations},
    phase_teleportation::{TeleportationOptions, teleport_phases},
    program::ProgramLimits,
    rewrite::Verification,
    simplify::{Equivalence, SimplifyOptions, check_equivalence, resynthesize},
};

fn main() -> geozx::Result<()> {
    let limits = ProgramLimits::default();
    let source = RandomProgram {
        qubits: 8,
        gates: 800,
        hadamard: 0.4,
        t: 0.04,
        seed: 1,
    };
    let source = source.generate(limits)?;
    // The proofs below need no matrices.
    let verification = Verification::NotRequested;
    let teleportation = TeleportationOptions {
        verification,
        ..Default::default()
    };
    let simplification = SimplifyOptions {
        verification,
        ..Default::default()
    };
    let teleported = teleport_phases(&source, teleportation)?.program;
    let local = optimize_local(&teleported, limits)?.program;
    let extracted = resynthesize(&teleported, limits, simplification)?;
    let extracted = optimize_local(&extracted, limits)?.program;
    let report = synthesize_pauli_rotations(&local, PauliSynthesisOptions::default())?;
    let rotations = optimize_local(&report.program, limits)?.program;
    println!("{} non-Clifford rotations", report.rotations);
    for (name, program) in [
        ("source", &source),
        ("local", &local),
        ("extracted", &extracted),
        ("rotations", &rotations),
    ] {
        assert_eq!(
            check_equivalence(&source, program, 1 << 26)?,
            Equivalence::Equal
        );
        println!(
            "{name:10} {:4} gates, {:4} CNOT",
            program.gates().len(),
            program.cnot_count()
        );
    }
    Ok(())
}
