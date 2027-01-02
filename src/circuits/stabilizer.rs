// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Exact pure stabilizer density states; global ket phase is outside this domain.
use crate::error::within;
use crate::{Cyclotomic8, Error, Result, circuit::Gate, program::Program};

use crate::pauli::PauliRow as Row;
pub use crate::pauli::{Pauli, SignedPauli};
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PauliExpectation {
    Positive,
    Negative,
    Zero,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MeasurementProbability {
    Certain,
    Half,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MeasurementReport {
    /// false is the +1 eigenspace; true is the -1 eigenspace.
    pub outcome: bool,
    pub probability: MeasurementProbability,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StabilizerLimits {
    pub max_qubits: usize,
    /// Work cap per public operation; from_program charges the complete program.
    pub max_work: usize,
}
impl Default for StabilizerLimits {
    fn default() -> Self {
        Self {
            max_qubits: 1024,
            max_work: 100_000_000,
        }
    }
}
/// Replace P by g P g^-1 for a Clifford gate g.
pub(crate) fn conjugate(row: &mut Row, gate: Gate) {
    match gate {
        Gate::H(q) => row.h(q),
        Gate::ZPhase { qubit, phase } | Gate::XPhase { qubit, phase } => {
            let x = matches!(gate, Gate::XPhase { .. });
            if x {
                row.h(qubit);
            }
            let turns = phase.numerator() * (2 / phase.denominator());
            for _ in 0..turns {
                row.s(qubit);
            }
            if x {
                row.h(qubit);
            }
        }
        Gate::Cnot { control, target } => {
            row.x[target] ^= row.x[control];
            row.z[control] ^= row.z[target];
        }
    }
}
/// Represents a normalized rank-one density operator, not a ket or a full unitary.
/// Derived equality compares tableau storage; use equivalent for density-state equality.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StabilizerState {
    qubits: usize,
    rows: Vec<Row>,
    limits: StabilizerLimits,
}
impl StabilizerState {
    fn charge(&self, work: Option<usize>) -> Result<()> {
        let limit = self.limits.max_work;
        within(work, limit, "max_work", Error::StabilizerLimit)?;
        Ok(())
    }
    fn gate_work(n: usize) -> Option<usize> {
        n.checked_mul(32)
    }
    fn query_work(n: usize) -> Option<usize> {
        n.checked_mul(n)
            .and_then(|v| v.checked_mul(16))
            .and_then(|v| n.checked_mul(16).and_then(|n| v.checked_add(n)))
    }
    pub fn zero(qubits: usize, limits: StabilizerLimits) -> Result<Self> {
        let state = Self {
            qubits,
            rows: vec![],
            limits,
        };
        if qubits > limits.max_qubits {
            return Err(Error::StabilizerLimit(Some("max_qubits")));
        }
        state.charge(qubits.checked_mul(qubits).and_then(|v| v.checked_mul(4)))?;
        let mut rows = vec![];
        for q in 0..qubits {
            let mut row = Row::identity(qubits);
            row.x[q] = true;
            rows.push(row);
        }
        for q in 0..qubits {
            let mut row = Row::identity(qubits);
            row.z[q] = true;
            rows.push(row);
        }
        Ok(Self { rows, ..state })
    }
    pub fn qubits(&self) -> usize {
        self.qubits
    }
    pub fn generators(&self) -> impl Iterator<Item = SignedPauli> + '_ {
        self.rows[self.qubits..].iter().map(Row::signed)
    }
    fn check_gate(&self, gate: Gate) -> Result<()> {
        match gate {
            Gate::H(q) | Gate::ZPhase { qubit: q, .. } | Gate::XPhase { qubit: q, .. } => {
                if q >= self.qubits {
                    return Err(Error::InvalidQubit);
                }
            }
            Gate::Cnot { control, target } => {
                if control >= self.qubits || target >= self.qubits || control == target {
                    return Err(Error::InvalidQubit);
                }
            }
        }
        if let Gate::ZPhase { phase, .. } | Gate::XPhase { phase, .. } = gate
            && 2 % phase.denominator() != 0
        {
            return Err(Error::UnsupportedStabilizerOperation);
        }
        Ok(())
    }
    pub fn apply(&mut self, gate: Gate) -> Result<()> {
        self.check_gate(gate)?;
        self.charge(Self::gate_work(self.qubits))?;
        for row in &mut self.rows {
            conjugate(row, gate);
        }
        Ok(())
    }
    /// Classical feedforward with an already resolved bit. Both branches validate the gate.
    pub fn apply_if(&mut self, condition: bool, gate: Gate) -> Result<()> {
        self.check_gate(gate)?;
        if condition {
            self.apply(gate)?;
        }
        Ok(())
    }
    pub fn apply_pauli(&mut self, qubit: usize, axis: Pauli) -> Result<()> {
        if qubit >= self.qubits {
            return Err(Error::InvalidQubit);
        }
        self.charge(Self::gate_work(self.qubits))?;
        let x = matches!(axis, Pauli::X | Pauli::Y);
        let z = matches!(axis, Pauli::Z | Pauli::Y);
        for row in &mut self.rows {
            row.phase = (row.phase + 2 * u8::from((x & row.z[qubit]) ^ (z & row.x[qubit]))) % 4;
        }
        Ok(())
    }
    fn observable(&self, axes: &[Pauli]) -> Result<Row> {
        if axes.len() != self.qubits {
            return Err(Error::ShapeMismatch);
        }
        self.charge(Self::query_work(self.qubits))?;
        Ok(Row::observable(axes))
    }
    fn deterministic(&self, observable: &Row) -> Result<PauliExpectation> {
        let mut product = Row::identity(self.qubits);
        for (i, row) in self.rows[..self.qubits].iter().enumerate() {
            if row.anticommutes(observable) {
                product.multiply(&self.rows[self.qubits + i]);
            }
        }
        if product.x != observable.x || product.z != observable.z {
            return Err(Error::InvalidStabilizerState);
        }
        match (product.phase + 4 - observable.phase) % 4 {
            0 => Ok(PauliExpectation::Positive),
            2 => Ok(PauliExpectation::Negative),
            _ => Err(Error::InvalidStabilizerState),
        }
    }
    /// Exact expectation of a Hermitian Pauli product: +1, -1, or zero.
    pub fn expectation(&self, axes: &[Pauli]) -> Result<PauliExpectation> {
        let observable = self.observable(axes)?;
        if self.rows[self.qubits..]
            .iter()
            .any(|row| row.anticommutes(&observable))
        {
            return Ok(PauliExpectation::Zero);
        }
        self.deterministic(&observable)
    }
    /// Select one measurement branch and normalize it. An impossible branch is atomic.
    pub fn postselect(&mut self, axes: &[Pauli], outcome: bool) -> Result<MeasurementReport> {
        let observable = self.observable(axes)?;
        if let Some(pivot) = self.rows[self.qubits..]
            .iter()
            .position(|row| row.anticommutes(&observable))
        {
            let old = self.rows[self.qubits + pivot].clone();
            for (i, row) in self.rows.iter_mut().enumerate() {
                if i != pivot && i != self.qubits + pivot && row.anticommutes(&observable) {
                    row.multiply(&old);
                }
            }
            self.rows[pivot] = old;
            self.rows[self.qubits + pivot] = observable;
            self.rows[self.qubits + pivot].phase =
                (self.rows[self.qubits + pivot].phase + 2 * u8::from(outcome)) % 4;
            Ok(MeasurementReport {
                outcome,
                probability: MeasurementProbability::Half,
            })
        } else {
            let expected = self.deterministic(&observable)?;
            if (expected == PauliExpectation::Negative) != outcome {
                return Err(Error::ImpossibleMeasurement);
            }
            Ok(MeasurementReport {
                outcome,
                probability: MeasurementProbability::Certain,
            })
        }
    }
    pub fn postselect_z(&mut self, qubit: usize, outcome: bool) -> Result<MeasurementReport> {
        if qubit >= self.qubits {
            return Err(Error::InvalidQubit);
        }
        let mut axes = vec![Pauli::I; self.qubits];
        axes[qubit] = Pauli::Z;
        self.postselect(&axes, outcome)
    }
    /// Reject explicit scalars: this API represents density states, not scalar-weighted maps.
    pub fn from_program(program: &Program, limits: StabilizerLimits) -> Result<Self> {
        if !program
            .scalar_value()
            .is_ok_and(|value| value == Cyclotomic8::ONE)
        {
            return Err(Error::UnsupportedStabilizerOperation);
        }
        let n = program.qubits();
        let mut state = Self::zero(n, limits)?;
        let total = Self::gate_work(n)
            .and_then(|work| work.checked_mul(program.gates().len()))
            .and_then(|work| {
                n.checked_mul(n)
                    .and_then(|n| n.checked_mul(4))
                    .and_then(|n| work.checked_add(n))
            });
        state.charge(total)?;
        for &gate in program.gates() {
            state.apply(gate)?;
        }
        Ok(state)
    }
    /// Equality of normalized density states; global ket phase is not compared.
    pub fn equivalent(&self, other: &Self) -> Result<bool> {
        if self.qubits != other.qubits {
            return Err(Error::ShapeMismatch);
        }
        self.charge(Self::query_work(self.qubits).and_then(|w| w.checked_mul(self.qubits)))?;
        for row in &self.rows[self.qubits..] {
            let generator = row.signed();
            let expected = if generator.negative {
                PauliExpectation::Negative
            } else {
                PauliExpectation::Positive
            };
            if other.expectation(&generator.axes)? != expected {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
#[path = "../../tests/unit/stabilizer.rs"]
mod tests;

/// Compare Clifford unitary programs up to global phase, not merely their action on |0>.
/// Explicit scalars must have exact unit norm. Zero/nonunitary scalars are rejected.
pub fn equivalent_clifford_programs_up_to_global_phase(
    left: &Program,
    right: &Program,
    limits: StabilizerLimits,
) -> Result<bool> {
    if left.qubits() != right.qubits() {
        return Err(Error::ShapeMismatch);
    }
    let n = left.qubits();
    if n > limits.max_qubits {
        return Err(Error::StabilizerLimit(Some("max_qubits")));
    }
    let work = n
        .checked_mul(n)
        .and_then(|x| x.checked_mul(12))
        .and_then(|storage| {
            left.gates()
                .len()
                .checked_add(right.gates().len())
                .and_then(|gates| {
                    StabilizerState::gate_work(n)
                        .and_then(|w| w.checked_add(1))
                        .and_then(|w| w.checked_mul(gates))
                        .and_then(|w| w.checked_add(storage))
                })
        });
    within(work, limits.max_work, "max_work", Error::StabilizerLimit)?;
    let normalized = |program: &Program| -> Result<Program> {
        let coefficient = crate::GlobalFactor {
            sqrt2_power: program.factor().sqrt2_power,
            phase: crate::RationalPhase::ZERO,
        }
        .apply_to_cyclotomic8(program.scalar())?;
        let norm = coefficient.checked_mul(coefficient.conjugate()?)?;
        if norm != Cyclotomic8::ONE {
            return Err(Error::UnsupportedStabilizerOperation);
        }
        Program::new(
            program.qubits(),
            program.gates().to_vec(),
            crate::program::ProgramLimits {
                max_qubits: program.qubits(),
                max_gates: program.gates().len(),
            },
        )
    };
    let left = StabilizerState::from_program(&normalized(left)?, limits)?;
    let right = StabilizerState::from_program(&normalized(right)?, limits)?;
    // Both X_i and Z_i images agree iff the Clifford conjugation actions agree.
    Ok(left.rows == right.rows)
}
