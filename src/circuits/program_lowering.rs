// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use super::{Program, ProgramLimits};
use crate::{
    Error, GlobalFactor, RationalAngle, RationalPhase, Result, SiteId, circuit::Gate,
    diagram::Operation, lowering::Lowering,
};
use std::collections::BTreeSet;
struct Sink {
    program: Program,
    limits: ProgramLimits,
    /// With ancillas, the first wire that starts and ends in the zero state.
    clean: Option<usize>,
}
impl Lowering for Sink {
    fn gate(&mut self, gate: Gate) -> Result<()> {
        if self.program.gates.len() == self.limits.max_gates {
            return Err(Error::ProgramLimit(Some("max_gates")));
        }
        gate.plan_with(|q| {
            if q < self.program.qubits {
                Ok(SiteId(0))
            } else {
                Err(Error::InvalidQubit)
            }
        })?;
        self.program.gates.push(gate);
        Ok(())
    }
    fn phase_factor(&mut self, qubit: usize, angle: RationalAngle) -> Result<()> {
        if qubit >= self.program.qubits {
            return Err(Error::InvalidQubit);
        }
        self.program.multiply_factor(GlobalFactor {
            sqrt2_power: 0,
            phase: angle.phase()?,
        })
    }
    fn controls(&self, controls: &[usize], target: usize) -> Result<()> {
        let mut seen = BTreeSet::new();
        seen.insert(target);
        if target >= self.program.qubits
            || controls
                .iter()
                .any(|&q| q >= self.program.qubits || !seen.insert(q))
        {
            return Err(Error::InvalidQubit);
        }
        Ok(())
    }
}
fn wires(gate: &Gate) -> impl Iterator<Item = usize> {
    let (a, b) = match *gate {
        Gate::Cnot { control, target } => (control, target),
        Gate::H(q) | Gate::ZPhase { qubit: q, .. } | Gate::XPhase { qubit: q, .. } => (q, q),
    };
    [a, b].into_iter()
}
impl Sink {
    fn data(&self, controls: &[usize], target: usize) -> Result<()> {
        self.controls(controls, target)?;
        let end = self.clean.unwrap_or(self.program.qubits);
        if target >= end || controls.iter().any(|&q| q >= end) {
            return Err(Error::InvalidQubit);
        }
        Ok(())
    }
    /// Many-controlled X from Toffoli gates. Listed clean wires are zero and hold products of controls;
    /// any other idle wire can be borrowed, because each toggle of it is undone.
    fn many_x(&mut self, controls: &[usize], target: usize, clean: &[usize]) -> Result<()> {
        let k = controls.len();
        let free = |q: &usize| *q != target && !controls.contains(q);
        let clean: Vec<_> = clean.iter().copied().filter(free).collect();
        let other = (0..self.program.qubits).filter(|q| free(q) && !clean.contains(q));
        // Clean wires come first.
        let idle: Vec<_> = clean.iter().copied().chain(other).collect();
        if k <= 2 || idle.is_empty() {
            let controls = controls.to_vec();
            return self.operation(&Operation::ControlledX { controls, target });
        }
        if clean.len() >= k - 2 {
            self.ladder(controls, &idle, true)?;
            self.toffoli(idle[k - 3], controls[k - 1], target)?;
            return self.ladder(controls, &idle, false);
        }
        if idle.len() >= k - 2 {
            // Toggling the last wire by the product between two uses leaves the product.
            for _ in 0..2 {
                self.toffoli(idle[k - 3], controls[k - 1], target)?;
                for j in (1..k - 2).rev() {
                    self.toffoli(idle[j - 1], controls[j + 1], idle[j])?;
                }
                self.ladder(controls, &idle, true)?;
            }
            return Ok(());
        }
        // Split over one wire; each half can then borrow the other half's controls.
        let middle = idle[0];
        let (left, right) = controls.split_at(k.div_ceil(2));
        let right = [right, &[middle]].concat();
        // A clean wire holds the first product, so the target is toggled only once. The
        // calls exclude their own wires from the clean ones.
        for step in 0..if clean.is_empty() { 4 } else { 3 } {
            if step % 2 == 0 {
                self.many_x(left, middle, &clean)?;
            } else {
                self.many_x(&right, target, &clean)?;
            }
        }
        Ok(())
    }
    /// Toggle work wire j by the product of controls 0..=j + 1, given clean work wires,
    /// or undo it.
    fn ladder(&mut self, controls: &[usize], work: &[usize], up: bool) -> Result<()> {
        let last = controls.len() - 2;
        for step in 0..last {
            let j = if up { step } else { last - 1 - step };
            let lower = if j == 0 { controls[0] } else { work[j - 1] };
            self.toffoli(lower, controls[j + 1], work[j])?;
        }
        Ok(())
    }
    fn many_phase(
        &mut self,
        controls: &[usize],
        target: usize,
        angle: RationalAngle,
    ) -> Result<()> {
        let k = controls.len();
        let clean: Vec<_> = (self.clean.unwrap_or(usize::MAX)..self.program.qubits).collect();
        if k > 2 && angle.phase()? == RationalPhase::new(1, 1)? {
            self.gate(Gate::H(target))?;
            self.many_x(controls, target, &clean)?;
            return self.gate(Gate::H(target));
        }
        match clean.split_first() {
            Some((&product, rest)) if k > 1 && angle.phase()?.denominator() > 1 => {
                self.many_x(controls, product, rest)?;
                self.controlled_phase(product, target, angle)?;
                self.many_x(controls, product, rest)
            }
            _ => self.operation(&Operation::ControlledPhase {
                controls: controls.to_vec(),
                target,
                angle,
            }),
        }
    }
}
pub(super) fn from_operations(
    qubits: usize,
    operations: &[Operation],
    ancillas: Option<usize>,
    limits: ProgramLimits,
) -> Result<Program> {
    let width = qubits
        .checked_add(ancillas.unwrap_or(0))
        .ok_or(Error::ProgramLimit(None))?;
    if operations.len() > limits.max_gates {
        return Err(Error::ProgramLimit(Some("max_gates")));
    }
    let mut sink = Sink {
        program: Program::new(width, vec![], limits)?,
        limits,
        clean: ancillas.map(|_| qubits),
    };
    for operation in operations {
        match (operation, ancillas) {
            (_, None) => sink.operation(operation)?,
            (Operation::ControlledX { controls, target }, _) => {
                sink.data(controls, *target)?;
                let clean: Vec<_> = (qubits..width).collect();
                sink.many_x(controls, *target, &clean)?;
            }
            (
                Operation::ControlledPhase {
                    controls,
                    target,
                    angle,
                },
                _,
            ) => {
                sink.data(controls, *target)?;
                sink.many_phase(controls, *target, *angle)?;
            }
            _ => {
                let start = sink.program.gates.len();
                sink.operation(operation)?;
                let used = &sink.program.gates[start..];
                if used.iter().any(|g| wires(g).any(|q| q >= qubits)) {
                    return Err(Error::InvalidQubit);
                }
            }
        }
    }
    Ok(sink.program)
}

#[cfg(test)]
#[path = "../../tests/unit/program_lowering.rs"]
mod tests;
