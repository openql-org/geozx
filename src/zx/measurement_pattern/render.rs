// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

use super::model::{MeasurementPattern, PatternCommand};
use crate::{
    Error, GlobalFactor, RationalPhase as P, Result,
    circuit::Gate,
    diagram::{Diagram, DiagramBuilder, DiagramLimits, Operation},
    pauli::Pauli,
};
struct Renderer {
    builder: DiagramBuilder,
    remaining: usize,
}
impl Renderer {
    fn emit(&mut self, op: impl Into<Operation>) -> Result<()> {
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or(Error::ExtractionLimit(Some("max_operations")))?;
        self.builder.append(op)
    }
}
impl MeasurementPattern {
    /// All-zero outcomes, including the exact source normalization and scalar.
    pub fn to_diagram(&self, limits: DiagramLimits) -> Result<Diagram> {
        self.render(&vec![false; self.measurements.len()], false, limits)
    }
    /// Selected branch without feedforward; it need not equal the source map.
    pub fn postselected_branch(&self, outcomes: &[bool], limits: DiagramLimits) -> Result<Diagram> {
        self.render(outcomes, false, limits)
    }
    /// Feedforward and exact branch phases make every branch equal to the source map.
    pub fn corrected_branch(&self, outcomes: &[bool], limits: DiagramLimits) -> Result<Diagram> {
        self.render(outcomes, true, limits)
    }
    fn render(&self, outcomes: &[bool], corrected: bool, limits: DiagramLimits) -> Result<Diagram> {
        if outcomes.len() != self.measurements.len() {
            return Err(Error::ShapeMismatch);
        }
        let mut renderer = Renderer {
            builder: DiagramBuilder::new(self.space.clone(), self.input_sites.clone(), limits)?,
            remaining: self.max_operations,
        };
        let mut phase = P::ZERO;
        for command in &self.commands {
            match *command {
                PatternCommand::PreparePlus { qubit, site } => {
                    renderer.emit(Operation::PrepareZero(site))?;
                    renderer.emit(Gate::H(qubit))?;
                }
                PatternCommand::Cz { a, b } => renderer.emit(Operation::Cz(a, b))?,
                PatternCommand::ZPhase { qubit, phase } => {
                    renderer.emit(Gate::ZPhase { qubit, phase })?
                }
                PatternCommand::Swap { a, b } => renderer.emit(Operation::Swap(a, b))?,
                PatternCommand::Measure { step } => {
                    let measurement = &self.measurements[step];
                    let qubit = measurement.qubit;
                    if measurement.angle != P::ZERO {
                        renderer.emit(Gate::ZPhase {
                            qubit,
                            phase: measurement.angle.negated(),
                        })?;
                    }
                    if outcomes[step] {
                        let outcome_gate = Gate::ZPhase {
                            qubit,
                            phase: P::new(1, 1)?,
                        };
                        renderer.emit(outcome_gate)?;
                    }
                    renderer.emit(Gate::H(qubit))?;
                    renderer.emit(Operation::ProjectZero(qubit))?;
                    if corrected && outcomes[step] {
                        for correction in &measurement.corrections {
                            let operation = match correction.axis {
                                Pauli::X => Some(Operation::Gate(Gate::XPhase {
                                    qubit: correction.qubit,
                                    phase: P::new(1, 1)?,
                                })),
                                Pauli::Y => Some(Operation::Y(correction.qubit)),
                                Pauli::Z => Some(Operation::Gate(Gate::ZPhase {
                                    qubit: correction.qubit,
                                    phase: P::new(1, 1)?,
                                })),
                                Pauli::I => None,
                            };
                            if let Some(operation) = operation {
                                renderer.emit(operation)?;
                            }
                        }
                        phase = phase.checked_add(measurement.phase_correction)?;
                    }
                }
            }
        }
        let mut diagram = renderer.builder.finish();
        diagram.multiply_factor(self.factor.checked_mul(GlobalFactor {
            sqrt2_power: 0,
            phase,
        })?)?;
        diagram.multiply_scalar(self.scalar)?;
        Ok(diagram)
    }
}
