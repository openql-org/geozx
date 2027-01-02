// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! Monodromies of local systems on a closed orbit, from matrices, braids, and diagrams.
use crate::{
    Cyclotomic8, Error, EvaluationLimits, Graph, Result,
    algebra::{
        rational::{Rational, RationalField},
        ring::{CyclotomicRing, Ring},
    },
    category::{Dagger, Functor, Morphism, expect_endomorphism},
    contraction::Coefficient,
    evaluate,
    numeric::Complex64,
    representation::{BraidRepresentation, LinearContext, LinearMap},
    topology::{Braid, TopologyLimits},
};
use std::fmt;

/// A ring with a homomorphism to the complex numbers whose image is closed under complex
/// conjugation. Prime fields have none, so their maps have no complex Euler factors.
pub trait ComplexEmbedding: Ring {
    /// The element whose image is the complex conjugate.
    fn conjugate(&self, value: &Self::Element) -> Result<Self::Element>;
    /// The image as a pair of `f64` estimates.
    fn embed(&self, value: &Self::Element) -> Result<Complex64>;
    /// The exact quotient by a positive integer. If it is not in the ring, the result is an
    /// `UnsupportedCoefficient`.
    fn divide(&self, value: &Self::Element, divisor: u32) -> Result<Self::Element>;
}
impl ComplexEmbedding for RationalField {
    fn conjugate(&self, value: &Rational) -> Result<Rational> {
        Ok(*value)
    }
    fn embed(&self, value: &Rational) -> Result<Complex64> {
        Complex64::new(value.numerator() as f64 / value.denominator() as f64, 0.)
    }
    fn divide(&self, value: &Rational, divisor: u32) -> Result<Rational> {
        value.checked_mul(Rational::new(1, i128::from(divisor))?)
    }
}
impl ComplexEmbedding for CyclotomicRing {
    fn conjugate(&self, value: &Cyclotomic8) -> Result<Cyclotomic8> {
        value.conjugate()
    }
    fn embed(&self, value: &Cyclotomic8) -> Result<Complex64> {
        Complex64::from_scalar(*value)
    }
    fn divide(&self, value: &Cyclotomic8, divisor: u32) -> Result<Cyclotomic8> {
        let twos = divisor.trailing_zeros();
        let odd = i128::from(divisor.checked_shr(twos).unwrap_or(0));
        let coefficients = value.coefficients();
        if odd == 0 || coefficients.iter().any(|c| c % odd != 0) {
            return Err(Error::UnsupportedCoefficient);
        }
        let exponent = value.exponent().checked_add(twos);
        let exponent = exponent.ok_or(Error::ArithmeticOverflow)?;
        Ok(Cyclotomic8::new(coefficients.map(|c| c / odd), exponent))
    }
}

/// An invertible endomorphism with its inverse: the transport of a local system once around a
/// circle in the direction of the flow.
#[derive(Clone)]
pub struct Monodromy<R: Ring> {
    forward: LinearMap<R>,
    inverse: LinearMap<R>,
    context: LinearContext<R>,
}
// The bound on the elements is not derived through the nested types.
impl<R: Ring + fmt::Debug> fmt::Debug for Monodromy<R>
where
    R::Element: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut output = f.debug_struct("Monodromy");
        output.field("forward", &self.forward);
        output.field("inverse", &self.inverse).finish()
    }
}
impl<R: Ring + Clone + PartialEq> Monodromy<R> {
    /// Check that the maps are inverse endomorphisms. Maps that are not inverse are an
    /// `InvalidLocalSystem`.
    pub fn new(
        forward: LinearMap<R>,
        inverse: LinearMap<R>,
        context: &LinearContext<R>,
    ) -> Result<Self> {
        let factors = forward.source();
        expect_endomorphism(&forward, &factors)?;
        // For square matrices over a commutative ring one inverse law implies the other.
        if inverse.after(&forward, context)? != LinearMap::identity(&factors, context)? {
            return Err(Error::InvalidLocalSystem);
        }
        Ok(Self {
            forward,
            inverse,
            context: context.clone(),
        })
    }
    /// The image of a braid on n strands, on the n-th tensor power of V. The choice of a braid
    /// for a prime is free data. It need not come from a representation of a Galois group.
    pub fn of_braid(
        representation: &BraidRepresentation<LinearMap<R>>,
        braid: &Braid,
    ) -> Result<Self> {
        let limits = TopologyLimits {
            max_strands: braid.strands(),
            max_crossings: braid.word().len(),
            ..Default::default()
        };
        let back = braid.dagger(&limits)?;
        let (forward, inverse) = (representation.map(braid)?, representation.map(&back)?);
        Self::new(forward, inverse, representation.context())
    }
    /// The transport once around the circle.
    pub fn forward(&self) -> &LinearMap<R> {
        &self.forward
    }
    /// The transport once around against the flow.
    pub fn backward(&self) -> &LinearMap<R> {
        &self.inverse
    }
    /// The ring, the dimension of V, and the limits.
    pub fn context(&self) -> &LinearContext<R> {
        &self.context
    }
    /// The circle with the opposite direction.
    pub fn inverse(&self) -> Self {
        Self {
            forward: self.inverse.clone(),
            inverse: self.forward.clone(),
            context: self.context.clone(),
        }
    }
    /// Transport along `first` and then along self. With steps of a subdivided circle the
    /// result is the monodromy at its first point.
    pub fn after(&self, first: &Self) -> Result<Self> {
        Ok(Self {
            forward: self.forward.after(&first.forward, &self.context)?,
            inverse: first.inverse.after(&self.inverse, &self.context)?,
            context: self.context.clone(),
        })
    }
    /// The transport along the loop that winds `rounds` times around the circle.
    pub fn power(&self, rounds: i64) -> Result<Self> {
        let one = LinearMap::identity(&self.forward.source(), &self.context)?;
        let mut result = Self::new(one.clone(), one, &self.context)?;
        let mut square = if rounds < 0 {
            self.inverse()
        } else {
            self.clone()
        };
        let mut left = rounds.unsigned_abs();
        while left > 0 {
            if left & 1 == 1 {
                result = square.after(&result)?;
            }
            left >>= 1;
            if left > 0 {
                square = square.after(&square)?;
            }
        }
        Ok(result)
    }
}
impl<R: ComplexEmbedding + Clone + PartialEq> Monodromy<R> {
    /// Take the conjugate transpose as the inverse. A map that is not unitary is an
    /// `InvalidLocalSystem`.
    pub fn unitary(map: LinearMap<R>, context: &LinearContext<R>) -> Result<Self> {
        let adjoint = adjoint(&map, context)?;
        Self::new(map, adjoint, context)
    }
    /// Whether the inverse is exactly the conjugate transpose.
    pub fn is_unitary(&self) -> Result<bool> {
        Ok(self.inverse == adjoint(&self.forward, &self.context)?)
    }
}
impl Monodromy<CyclotomicRing> {
    /// The exact map of a diagram, with its scalar. Maps that are not unitary are an
    /// `InvalidLocalSystem`; give an inverse to `new` for them.
    pub fn of_diagram(graph: &Graph, limits: EvaluationLimits) -> Result<Self> {
        let matrix = evaluate(graph, limits)?;
        let context = LinearContext::new(CyclotomicRing, 2, limits)?;
        let map = LinearMap::new(matrix.inputs(), matrix.outputs(), matrix.data(), &context)?;
        Self::unitary(map, &context)
    }
}
fn adjoint<R: ComplexEmbedding + Clone + PartialEq>(
    map: &LinearMap<R>,
    context: &LinearContext<R>,
) -> Result<LinearMap<R>> {
    let data = map.tensor().data();
    let columns = context.size(map.source())?;
    let entries = (0..columns).flat_map(|c| data[c..].iter().step_by(columns));
    let entries = entries.map(|x| context.ring().conjugate(x));
    let entries = entries.collect::<Result<Vec<_>>>()?;
    LinearMap::new(map.target(), map.source(), &entries, context)
}

/// The values of the closed diagrams that join the outputs of D^m to the inputs, for m from 0
/// to `rounds`. They are the traces of the powers of the map of D, with the exact scalar of
/// every copy. Inputs and outputs must have the same sites in order.
pub fn diagram_traces(
    graph: &Graph,
    rounds: usize,
    limits: EvaluationLimits,
) -> Result<Vec<Cyclotomic8>> {
    let wires = u32::try_from(graph.inputs().len())
        .ok()
        .ok_or(Error::EvaluationLimit(None))?;
    let dimension = 1i128.checked_shl(wires).filter(|&d| d > 0);
    let dimension = dimension.ok_or(Error::EvaluationLimit(None))?;
    let mut traces = vec![Cyclotomic8::integer(dimension)];
    let mut power = graph.clone();
    for m in 1..=rounds {
        if m > 1 {
            power = power.compose(graph)?;
        }
        traces.push(evaluate(&power.clone().trace()?, limits)?.data()[0]);
    }
    Ok(traces)
}
