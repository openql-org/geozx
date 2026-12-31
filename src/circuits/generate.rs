// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Reproducible random gate programs for experiments and tests.
use crate::{
    Error, RationalPhase as P, Result,
    circuit::Gate,
    program::{Program, ProgramLimits},
    random::Random,
};

/// Each gate is H with probability `hadamard`, T with probability `t`, and otherwise
/// CNOT, on independent uniform qubits.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct RandomProgram {
    pub qubits: usize,
    pub gates: usize,
    pub hadamard: f64,
    pub t: f64,
    pub seed: u64,
}
impl RandomProgram {
    /// The same parameters always generate the same program.
    pub fn generate(&self, limits: ProgramLimits) -> Result<Program> {
        let valid = |p: f64| (0. ..=1.).contains(&p);
        let phases = self.hadamard + self.t;
        // One qubit admits no CNOT.
        let fits = valid(phases) && (self.qubits > 1 || phases == 1.);
        if !valid(self.hadamard) || !valid(self.t) || !fits {
            return Err(Error::InvalidProgram);
        }
        if self.qubits > limits.max_qubits || self.gates > limits.max_gates {
            return Err(Error::ProgramLimit);
        }
        if self.qubits == 0 {
            return Err(Error::InvalidQubit);
        }
        let mut random = Random(self.seed);
        let mut gates = Vec::with_capacity(self.gates);
        let phase = P::new(1, 4)?;
        for _ in 0..self.gates {
            let kind = random.unit();
            let qubit = random.below(self.qubits);
            gates.push(if kind < self.hadamard {
                Gate::H(qubit)
            } else if kind < phases {
                Gate::ZPhase { qubit, phase }
            } else {
                let offset = 1 + random.below(self.qubits - 1);
                Gate::Cnot {
                    control: qubit,
                    target: (qubit + offset) % self.qubits,
                }
            });
        }
        Program::new(self.qubits, gates, limits)
    }
}
