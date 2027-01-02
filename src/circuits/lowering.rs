// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Shared phase-sensitive decomposition; sinks own placement and resource limits.
use crate::{
    Error, RationalAngle as A, RationalPhase as P, Result, circuit::Gate, diagram::Operation,
};
pub(crate) trait Lowering {
    fn gate(&mut self, gate: Gate) -> Result<()>;
    fn phase_factor(&mut self, qubit: usize, angle: A) -> Result<()>;
    fn controls(&self, controls: &[usize], target: usize) -> Result<()>;
    fn z(&mut self, q: usize, angle: A) -> Result<()> {
        self.gate(Gate::ZPhase {
            qubit: q,
            phase: angle.phase()?,
        })
    }
    fn x(&mut self, q: usize, angle: A) -> Result<()> {
        self.gate(Gate::XPhase {
            qubit: q,
            phase: angle.phase()?,
        })
    }
    fn cx(&mut self, control: usize, target: usize) -> Result<()> {
        self.gate(Gate::Cnot { control, target })
    }
    fn rz(&mut self, q: usize, angle: A) -> Result<()> {
        self.z(q, angle)?;
        self.phase_factor(q, angle.half()?.negated()?)
    }
    fn rx(&mut self, q: usize, angle: A) -> Result<()> {
        self.x(q, angle)?;
        self.phase_factor(q, angle.half()?.negated()?)
    }
    fn ry(&mut self, q: usize, angle: A) -> Result<()> {
        self.z(q, A::new(-1, 2)?)?;
        self.rx(q, angle)?;
        self.z(q, A::new(1, 2)?)
    }
    fn u3(&mut self, q: usize, theta: A, phi: A, lambda: A) -> Result<()> {
        self.z(q, lambda)?;
        self.ry(q, theta)?;
        self.z(q, phi)
    }
    fn controlled_phase(&mut self, c: usize, t: usize, angle: A) -> Result<()> {
        let half = angle.half()?;
        self.z(c, half)?;
        self.z(t, half)?;
        self.cx(c, t)?;
        self.z(t, half.negated()?)?;
        self.cx(c, t)
    }
    fn controlled_u(
        &mut self,
        c: usize,
        t: usize,
        theta: A,
        phi: A,
        lambda: A,
        gamma: A,
    ) -> Result<()> {
        let sum = phi.checked_add(lambda)?.half()?;
        let difference = lambda.checked_add(phi.negated()?)?.half()?;
        self.rz(t, difference)?;
        self.cx(c, t)?;
        self.rz(t, sum.negated()?)?;
        self.ry(t, theta.half()?.negated()?)?;
        self.cx(c, t)?;
        self.ry(t, theta.half()?)?;
        self.rz(t, phi)?;
        self.z(c, sum.checked_add(gamma)?)
    }
    fn toffoli(&mut self, a: usize, b: usize, t: usize) -> Result<()> {
        let quarter = A::new(1, 4)?;
        let minus = quarter.negated()?;
        self.gate(Gate::H(t))?;
        self.cx(b, t)?;
        self.z(t, minus)?;
        self.cx(a, t)?;
        self.z(t, quarter)?;
        self.cx(b, t)?;
        self.z(t, minus)?;
        self.cx(a, t)?;
        self.z(b, quarter)?;
        self.z(t, quarter)?;
        self.gate(Gate::H(t))?;
        self.cx(a, b)?;
        self.z(a, quarter)?;
        self.z(b, minus)?;
        self.cx(a, b)
    }

    /// Product of n bits is the signed sum of their nonempty XORs / 2^(n-1). The parities
    /// whose last wire is k follow a Gray code on wire k, for 2^n - 2 CNOT gates in all.
    fn multi_phase_parities(&mut self, controls: &[usize], target: usize, angle: A) -> Result<()> {
        if angle.phase()? == P::ZERO {
            return Ok(());
        }
        let mut qubits = controls.to_vec();
        qubits.push(target);
        let count = 1usize
            .checked_shl(
                u32::try_from(qubits.len())
                    .ok()
                    .ok_or(Error::ProgramLimit(None))?,
            )
            .ok_or(Error::ProgramLimit(None))?;
        let mut weight = angle;
        for _ in 1..qubits.len() {
            weight = weight.half()?;
        }
        let minus = weight.negated()?;
        self.z(qubits[0], weight)?;
        for (k, &wire) in qubits.iter().enumerate().skip(1) {
            // Step s changes the bit of the lowest set position of s; the last step,
            // s = 2^k, changes the top bit and restores the wire.
            self.z(wire, weight)?;
            for step in 1..=count >> (qubits.len() - k) {
                let changed = (step.trailing_zeros() as usize).min(k - 1);
                self.cx(qubits[changed], wire)?;
                if step < 1 << k {
                    // The Gray code word of s has the parity of s.
                    self.z(wire, if step % 2 == 0 { weight } else { minus })?;
                }
            }
        }
        Ok(())
    }
    fn operation(&mut self, operation: &Operation) -> Result<()> {
        match operation.clone() {
            Operation::Gate(gate) => self.gate(gate),
            Operation::Cz(a, b) => {
                self.controls(&[a], b)?;
                self.gate(Gate::H(b))?;
                self.cx(a, b)?;
                self.gate(Gate::H(b))
            }
            Operation::Swap(a, b) => {
                self.controls(&[a], b)?;
                self.cx(a, b)?;
                self.cx(b, a)?;
                self.cx(a, b)
            }
            Operation::Y(q) => {
                self.z(q, A::new(1, 1)?)?;
                self.x(q, A::new(1, 1)?)?;
                self.phase_factor(q, A::new(1, 2)?)
            }
            Operation::Rx { qubit, angle } => self.rx(qubit, angle),
            Operation::Ry { qubit, angle } => self.ry(qubit, angle),
            Operation::Rz { qubit, angle } => self.rz(qubit, angle),
            Operation::U3 {
                qubit,
                theta,
                phi,
                lambda,
            } => self.u3(qubit, theta, phi, lambda),
            Operation::Crz {
                control,
                target,
                angle,
            } => {
                self.controls(&[control], target)?;
                self.controlled_phase(control, target, angle)?;
                self.z(control, angle.half()?.negated()?)
            }
            Operation::Crx {
                control,
                target,
                angle,
            } => {
                self.controls(&[control], target)?;
                self.gate(Gate::H(target))?;
                self.operation(&Operation::Crz {
                    control,
                    target,
                    angle,
                })?;
                self.gate(Gate::H(target))
            }
            Operation::Cry {
                control,
                target,
                angle,
            } => {
                self.controls(&[control], target)?;
                self.controlled_u(control, target, angle, A::ZERO, A::ZERO, A::ZERO)
            }
            Operation::ControlledU {
                control,
                target,
                theta,
                phi,
                lambda,
                gamma,
            } => {
                self.controls(&[control], target)?;
                self.controlled_u(control, target, theta, phi, lambda, gamma)
            }
            Operation::Rzz { a, b, angle } => {
                self.controls(&[a], b)?;
                self.cx(a, b)?;
                self.rz(b, angle)?;
                self.cx(a, b)
            }
            Operation::Rxx { a, b, angle } => {
                self.controls(&[a], b)?;
                self.gate(Gate::H(a))?;
                self.gate(Gate::H(b))?;
                self.operation(&Operation::Rzz { a, b, angle })?;
                self.gate(Gate::H(a))?;
                self.gate(Gate::H(b))
            }
            Operation::ControlledSwap { control, a, b } => {
                self.controls(&[control, a], b)?;
                self.cx(b, a)?;
                self.toffoli(control, a, b)?;
                self.cx(b, a)
            }
            Operation::ControlledX { controls, target } => {
                self.controls(&controls, target)?;
                match controls.as_slice() {
                    [] => self.x(target, A::new(1, 1)?),
                    [c] => self.cx(*c, target),
                    [a, b] => self.toffoli(*a, *b, target),
                    _ => {
                        self.gate(Gate::H(target))?;
                        self.multi_phase_parities(&controls, target, A::new(1, 1)?)?;
                        self.gate(Gate::H(target))
                    }
                }
            }
            Operation::ControlledPhase {
                controls,
                target,
                angle,
            } => {
                self.controls(&controls, target)?;
                match controls.as_slice() {
                    [] => self.z(target, angle),
                    [c] => self.controlled_phase(*c, target, angle),
                    _ => self.multi_phase_parities(&controls, target, angle),
                }
            }
            Operation::PrepareZero(_) | Operation::ProjectZero(_) => {
                Err(Error::UnsupportedProgramOperation)
            }
        }
    }
}
