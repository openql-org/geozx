// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Unplaced gate programs; placement is explicit when converting to a graph.
use crate::error::within;
use crate::{Cyclotomic8, Error, EuclideanSpace, Graph, Result, circuit::Gate};
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProgramLimits {
    pub max_qubits: usize,
    pub max_gates: usize,
}
impl ProgramLimits {
    pub(crate) fn check(&self, qubits: usize, gates: usize) -> Result<()> {
        let limit = Error::ProgramLimit;
        within(Some(qubits), self.max_qubits, "max_qubits", limit)?;
        within(Some(gates), self.max_gates, "max_gates", limit)?;
        Ok(())
    }
}
impl Default for ProgramLimits {
    fn default() -> Self {
        Self {
            max_qubits: 64,
            max_gates: 10000,
        }
    }
}
#[derive(Debug, Clone, PartialEq)]
pub struct Program {
    qubits: usize,
    gates: Vec<Gate>,
    scalar: Cyclotomic8,
    factor: crate::GlobalFactor,
}
#[path = "program_lowering.rs"]
mod lowering;
impl Program {
    /// Lower supported unitary operations without ancillas, retaining global phase.
    pub fn from_operations(
        qubits: usize,
        operations: &[crate::diagram::Operation],
        limits: ProgramLimits,
    ) -> Result<Self> {
        lowering::from_operations(qubits, operations, None, limits)
    }
    /// Lower on `qubits + ancillas` wires. The ancillas follow the operand wires, must
    /// start in the zero state, and return to it. Gates with many controls become Toffoli
    /// gates if an ancilla or another idle wire is available, which avoids phases finer
    /// than pi/4 for many-controlled X and Z.
    pub fn from_operations_with_ancillas(
        qubits: usize,
        operations: &[crate::diagram::Operation],
        ancillas: usize,
        limits: ProgramLimits,
    ) -> Result<Self> {
        lowering::from_operations(qubits, operations, Some(ancillas), limits)
    }

    pub fn new(qubits: usize, gates: Vec<Gate>, limits: ProgramLimits) -> Result<Self> {
        limits.check(qubits, gates.len())?;
        let space = EuclideanSpace::new(0);
        let sites = vec![space.standard_site().unwrap(); qubits];
        for &gate in &gates {
            gate.plan(&sites)?;
        }
        Ok(Self {
            qubits,
            gates,
            scalar: Cyclotomic8::ONE,
            factor: crate::GlobalFactor::ONE,
        })
    }
    pub fn qubits(&self) -> usize {
        self.qubits
    }
    pub fn gates(&self) -> &[Gate] {
        &self.gates
    }
    pub fn scalar(&self) -> Cyclotomic8 {
        self.scalar
    }
    /// Complete global multiplier is scalar() times factor().
    pub fn factor(&self) -> crate::GlobalFactor {
        self.factor
    }
    pub fn multiply_factor(&mut self, value: crate::GlobalFactor) -> Result<()> {
        self.factor = self.factor.checked_mul(value)?;
        Ok(())
    }
    pub fn scalar_value(&self) -> Result<Cyclotomic8> {
        self.factor.apply_to_cyclotomic8(self.scalar)
    }
    pub(crate) fn inherit_factor(&mut self, source: &Self) {
        self.factor = source.factor;
    }
    /// Multiply exactly; powers of sqrt(2) that do not fit scalar() move to factor().
    pub fn multiply_scalar(&mut self, value: Cyclotomic8) -> Result<()> {
        let (scalar, factor) = self.factor.multiply_coefficients(self.scalar, value)?;
        self.scalar = scalar;
        self.factor = factor;
        Ok(())
    }
    /// Factor-preserving ordinary R^0 construction, independent of coefficient expansion.
    pub fn to_diagram(
        &self,
        limits: crate::diagram::DiagramLimits,
    ) -> Result<crate::diagram::Diagram> {
        let space = EuclideanSpace::new(0);
        let site = space.standard_site().unwrap();
        let mut builder =
            crate::diagram::DiagramBuilder::new(space, vec![site; self.qubits], limits)?;
        for &gate in &self.gates {
            builder.append(gate)?;
        }
        let mut diagram = builder.finish();
        diagram.multiply_scalar(self.scalar)?;
        diagram.multiply_factor(self.factor)?;
        Ok(diagram)
    }
    /// Materialize the ordinary graph scalar in bounded Cyclotomic8 arithmetic.
    pub fn to_graph(&self) -> Result<Graph> {
        self.to_diagram(crate::diagram::DiagramLimits::default())?
            .to_graph()
    }
    /// Reverse gate order and conjugate the full scalar; this is not scalar inversion.
    pub fn adjoint(&self, limits: ProgramLimits) -> Result<Self> {
        limits.check(self.qubits, self.gates.len())?;
        let scalar = self.scalar.conjugate()?;
        let gates = self
            .gates
            .iter()
            .rev()
            .copied()
            .map(Gate::adjoint)
            .collect();
        let mut result = Self::new(self.qubits, gates, limits)?;
        result.scalar = scalar;
        result.factor = self.factor.conjugate();
        Ok(result)
    }
    fn combined_capacity(&self, rhs: &Self, qubits: usize, limits: ProgramLimits) -> Result<usize> {
        let count = self
            .gates
            .len()
            .checked_add(rhs.gates.len())
            .ok_or(Error::ProgramLimit(None))?;
        limits.check(qubits, count)?;
        Ok(count)
    }
    /// Apply rhs first, then self. Logical widths must agree.
    pub fn compose(&self, rhs: &Self, limits: ProgramLimits) -> Result<Self> {
        if self.qubits != rhs.qubits {
            return Err(Error::BoundaryTypeMismatch);
        }
        let count = self.combined_capacity(rhs, self.qubits, limits)?;
        let (scalar, factor) = self
            .factor
            .checked_mul(rhs.factor)?
            .multiply_coefficients(self.scalar, rhs.scalar)?;
        let mut gates = Vec::with_capacity(count);
        gates.extend_from_slice(&rhs.gates);
        gates.extend_from_slice(&self.gates);
        let mut result = Self::new(self.qubits, gates, limits)?;
        result.scalar = scalar;
        result.factor = factor;
        Ok(result)
    }
    /// Place self on the more significant wires, followed by rhs on shifted wires.
    pub fn tensor(&self, rhs: &Self, limits: ProgramLimits) -> Result<Self> {
        let qubits = self
            .qubits
            .checked_add(rhs.qubits)
            .ok_or(Error::ProgramLimit(None))?;
        let count = self.combined_capacity(rhs, qubits, limits)?;
        let (scalar, factor) = self
            .factor
            .checked_mul(rhs.factor)?
            .multiply_coefficients(self.scalar, rhs.scalar)?;
        let mut gates = Vec::with_capacity(count);
        gates.extend_from_slice(&self.gates);
        for &gate in &rhs.gates {
            gates.push(gate.shifted(self.qubits)?);
        }
        let mut result = Self::new(qubits, gates, limits)?;
        result.scalar = scalar;
        result.factor = factor;
        Ok(result)
    }
    /// Exact matrices after factoring out an identical nonzero global multiplier.
    pub(crate) fn compare_exact(
        &self,
        rhs: &Self,
        limits: crate::EvaluationLimits,
    ) -> Result<bool> {
        let shared = self.factor == rhs.factor;
        let mut left = self.clone();
        let mut right = rhs.clone();
        if shared {
            left.factor = crate::GlobalFactor::ONE;
            right.factor = crate::GlobalFactor::ONE;
        }
        let diagram_limits = crate::diagram::DiagramLimits::default();
        let left = left.to_diagram(diagram_limits)?;
        let left = left.to_factored_graph()?;
        let right = right.to_diagram(diagram_limits)?;
        let right = right.to_factored_graph()?;
        if crate::evaluate(&left, limits)? != crate::evaluate(&right, limits)? {
            return Err(Error::SemanticMismatch);
        }
        Ok(shared && self.factor != crate::GlobalFactor::ONE)
    }
    pub fn cnot_count(&self) -> usize {
        self.gates
            .iter()
            .filter(|gate| matches!(gate, Gate::Cnot { .. }))
            .count()
    }
    /// None means some phase is outside the Clifford+T gate family.
    pub fn t_count(&self) -> Option<usize> {
        Self::count_t(&self.gates)
    }
    pub(crate) fn count_t(gates: &[Gate]) -> Option<usize> {
        let mut count = 0;
        for gate in gates {
            if let Gate::ZPhase { phase, .. } | Gate::XPhase { phase, .. } = gate {
                if 4 % phase.denominator() != 0 {
                    return None;
                }
                count += usize::from(phase.denominator() == 4);
            }
        }
        Some(count)
    }
}
