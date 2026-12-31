// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Finite computational interface to strict monoidal categories and their functors.
//!
//! Types implement operations, not laws: Rust does not prove associativity,
//! interchange, or functoriality. Equality is likewise a property of each type:
//! Matrix equality is semantic, while Program and Braid equality compare words.
use crate::{
    Error, EvaluationLimits, Matrix, Result,
    diagram::DiagramLimits,
    evaluate,
    program::{Program, ProgramLimits},
};

/// An arrow with explicit endpoints. Context carries resource limits.
pub trait Morphism: Clone {
    type Object: Clone + PartialEq;
    type Context;
    fn source(&self) -> Self::Object;
    fn target(&self) -> Self::Object;
    fn identity(object: &Self::Object, context: &Self::Context) -> Result<Self>;
    /// Apply first, then self.
    fn after(&self, first: &Self, context: &Self::Context) -> Result<Self>;
}
/// Parallel composition, with self on the left.
pub trait Monoidal: Morphism {
    fn beside(&self, right: &Self, context: &Self::Context) -> Result<Self>;
}
/// An identity-on-objects contravariant involution.
pub trait Dagger: Morphism {
    fn dagger(&self, context: &Self::Context) -> Result<Self>;
}
pub trait Functor {
    type Source: Morphism;
    type Target: Morphism;
    fn object(
        &self,
        object: &<Self::Source as Morphism>::Object,
    ) -> Result<<Self::Target as Morphism>::Object>;
    fn map(&self, morphism: &Self::Source) -> Result<Self::Target>;
}

/// Check F(after . first) = F(after) . F(first) for one pair of arrows.
pub fn preserves_composition<F: Functor>(
    functor: &F,
    after: &F::Source,
    first: &F::Source,
    source: &<F::Source as Morphism>::Context,
    target: &<F::Target as Morphism>::Context,
) -> Result<bool>
where
    F::Target: PartialEq,
{
    let whole = functor.map(&after.after(first, source)?)?;
    Ok(whole == functor.map(after)?.after(&functor.map(first)?, target)?)
}
/// Check F(left (x) right) = F(left) (x) F(right) for one pair of arrows.
pub fn preserves_tensor<F: Functor>(
    functor: &F,
    left: &F::Source,
    right: &F::Source,
    source: &<F::Source as Morphism>::Context,
    target: &<F::Target as Morphism>::Context,
) -> Result<bool>
where
    F::Source: Monoidal,
    F::Target: Monoidal + PartialEq,
{
    let whole = functor.map(&left.beside(right, source)?)?;
    Ok(whole == functor.map(left)?.beside(&functor.map(right)?, target)?)
}

/// Objects are qubit counts; arrows are exact matrices.
impl Morphism for Matrix {
    type Object = usize;
    type Context = EvaluationLimits;
    fn source(&self) -> usize {
        self.inputs()
    }
    fn target(&self) -> usize {
        self.outputs()
    }
    fn identity(qubits: &usize, limits: &EvaluationLimits) -> Result<Self> {
        Matrix::identity(*qubits, *limits)
    }
    fn after(&self, first: &Self, limits: &EvaluationLimits) -> Result<Self> {
        self.compose(first, *limits)
    }
}
impl Monoidal for Matrix {
    fn beside(&self, right: &Self, limits: &EvaluationLimits) -> Result<Self> {
        self.tensor(right, *limits)
    }
}
impl Dagger for Matrix {
    fn dagger(&self, limits: &EvaluationLimits) -> Result<Self> {
        self.adjoint(*limits)
    }
}

/// Objects are qubit counts; arrows are gate words with an exact global scalar.
impl Morphism for Program {
    type Object = usize;
    type Context = ProgramLimits;
    fn source(&self) -> usize {
        self.qubits()
    }
    fn target(&self) -> usize {
        self.qubits()
    }
    fn identity(qubits: &usize, limits: &ProgramLimits) -> Result<Self> {
        Program::new(*qubits, vec![], *limits)
    }
    fn after(&self, first: &Self, limits: &ProgramLimits) -> Result<Self> {
        self.compose(first, *limits)
    }
}
impl Monoidal for Program {
    fn beside(&self, right: &Self, limits: &ProgramLimits) -> Result<Self> {
        self.tensor(right, *limits)
    }
}
impl Dagger for Program {
    fn dagger(&self, limits: &ProgramLimits) -> Result<Self> {
        self.adjoint(*limits)
    }
}

/// The interpretation of gate programs as exact matrices, through a ZX graph.
#[derive(Debug, Clone, Copy, Default)]
pub struct ProgramSemantics {
    pub diagram: DiagramLimits,
    pub evaluation: EvaluationLimits,
}
impl Functor for ProgramSemantics {
    type Source = Program;
    type Target = Matrix;
    fn object(&self, qubits: &usize) -> Result<usize> {
        Ok(*qubits)
    }
    fn map(&self, program: &Program) -> Result<Matrix> {
        let graph = program.to_diagram(self.diagram)?.to_factored_graph()?;
        evaluate(&graph, self.evaluation)
    }
}

/// Reject arrows whose endpoints are not the expected object.
pub(crate) fn expect_endomorphism<M: Morphism>(arrow: &M, object: &M::Object) -> Result<()> {
    if arrow.source() != *object || arrow.target() != *object {
        return Err(Error::BoundaryTypeMismatch);
    }
    Ok(())
}
