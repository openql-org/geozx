// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Functors from braids into any monoidal category with a Yang-Baxter operator.
mod census;
mod linear;
pub use census::{
    BinaryYangBaxterCensus, GaugeOrbit, binary_yang_baxter_census, binary_yang_baxter_operator,
};
pub(crate) use linear::power_sums;
pub use linear::{LinearContext, LinearMap};

use crate::{
    Cyclotomic8 as C, Error, EvaluationLimits, GlobalFactor, Matrix, RationalPhase, Result,
    algebra::ring::{PrimeField, Ring},
    category::{Dagger, Functor, Monoidal, Morphism, ProgramSemantics, expect_endomorphism},
    circuit::Gate,
    program::{Program, ProgramLimits},
    topology::Braid,
};

/// An invertible arrow R on two strands with
/// (R (x) 1)(1 (x) R)(R (x) 1) = (1 (x) R)(R (x) 1)(1 (x) R).
#[derive(Debug, Clone)]
pub struct YangBaxterOperator<M> {
    forward: M,
    inverse: M,
}
impl<M: Monoidal<Object = usize>> YangBaxterOperator<M> {
    /// Check both inverse laws and the braid relation with the supplied equality.
    pub fn new(
        forward: M,
        inverse: M,
        context: &M::Context,
        equal: impl Fn(&M, &M) -> Result<bool>,
    ) -> Result<Self> {
        expect_endomorphism(&forward, &2)?;
        expect_endomorphism(&inverse, &2)?;
        let one = M::identity(&1, context)?;
        let two = M::identity(&2, context)?;
        let left = forward.beside(&one, context)?;
        let right = one.beside(&forward, context)?;
        let triple = |a: &M, b: &M| a.after(b, context)?.after(a, context);
        let holds = equal(&forward.after(&inverse, context)?, &two)?
            && equal(&inverse.after(&forward, context)?, &two)?
            && equal(&triple(&left, &right)?, &triple(&right, &left)?)?;
        if !holds {
            return Err(Error::InvalidYangBaxterOperator);
        }
        Ok(Self { forward, inverse })
    }
    pub fn forward(&self) -> &M {
        &self.forward
    }
    pub fn inverse(&self) -> &M {
        &self.inverse
    }
}
impl<R: Ring + Clone + PartialEq> YangBaxterOperator<LinearMap<R>> {
    /// The symmetry of V (x) V. The trace of a braid is then d to the number of
    /// components of its closure, which is a link invariant.
    pub fn swap(context: &LinearContext<R>) -> Result<Self> {
        let swap = LinearMap::swap(context)?;
        Self::new(swap.clone(), swap, context, |a, b| Ok(a == b))
    }
}
impl YangBaxterOperator<LinearMap<PrimeField>> {
    /// Compute the inverse, then check the laws. A singular map gives InvalidUnit, even
    /// if it satisfies the braid relation.
    pub fn over_field(
        forward: LinearMap<PrimeField>,
        context: &LinearContext<PrimeField>,
    ) -> Result<Self> {
        let inverse = forward.inverse(context)?;
        Self::new(forward, inverse, context, |a, b| Ok(a == b))
    }
    /// The operator (g (x) g) R (g (x) g)^-1 in another basis of V. Independent changes
    /// of the two factors need not preserve the braid relation and are not offered.
    pub fn change_basis(
        &self,
        g: &LinearMap<PrimeField>,
        context: &LinearContext<PrimeField>,
    ) -> Result<Self> {
        expect_endomorphism(g, &1)?;
        let both = g.beside(g, context)?;
        let back = both.inverse(context)?;
        let image = both.after(&self.forward, context)?.after(&back, context)?;
        Self::over_field(image, context)
    }
}
impl YangBaxterOperator<Matrix> {
    /// R = A + A^-1 U at A = exp(i*pi*power/4), where U is the Temperley-Lieb
    /// generator with U^2 = (-A^2 - A^-2) U.
    pub fn kauffman(power: u8, limits: EvaluationLimits) -> Result<Self> {
        let build = |k: u8| {
            // Coefficient A^k of the identity and A^-k of U; U is the same for both.
            // Its entries are at |01>, |10> in row-major order.
            let square = 2 * (power % 4);
            let u = [
                (5, C::omega(square).checked_neg()?),
                (6, C::ONE),
                (9, C::ONE),
                (10, C::omega(8 - square).checked_neg()?),
            ];
            let mut data = vec![C::ZERO; 16];
            for i in 0..4 {
                data[5 * i] = C::omega(k);
            }
            for (at, value) in u {
                data[at] = data[at].checked_add(C::omega(8 - k).checked_mul(value)?)?;
            }
            Matrix::new(2, 2, data, limits)
        };
        let k = power % 8;
        Self::new(build(k)?, build((8 - k) % 8)?, &limits, |a, b| Ok(a == b))
    }
}
impl YangBaxterOperator<Program> {
    /// exp(i*pi/4 * X (x) Y), a Clifford operator taking basis states to Bell states.
    /// The laws are checked on exact matrices.
    pub fn bell(limits: ProgramLimits, semantics: &ProgramSemantics) -> Result<Self> {
        let z = |qubit, numerator, denominator| {
            Ok(Gate::ZPhase {
                qubit,
                phase: RationalPhase::new(numerator, denominator)?,
            })
        };
        let cnot = Gate::Cnot {
            control: 0,
            target: 1,
        };
        // H and S H conjugate Z to X and Y; CNOT conjugates 1 (x) Z to Z (x) Z.
        let gates = vec![
            Gate::H(0),
            z(1, 3, 2)?,
            Gate::H(1),
            cnot,
            z(1, 3, 2)?,
            cnot,
            Gate::H(0),
            Gate::H(1),
            z(1, 1, 2)?,
        ];
        let mut forward = Program::new(2, gates, limits)?;
        let factor = GlobalFactor {
            sqrt2_power: 0,
            phase: RationalPhase::new(1, 4)?,
        };
        forward.multiply_factor(factor)?;
        let inverse = forward.dagger(&limits)?;
        Self::new(forward, inverse, &limits, |a, b| {
            Ok(semantics.map(a)? == semantics.map(b)?)
        })
    }
}

/// The monoidal functor sending one strand to one object and sigma_1 to R.
#[derive(Debug, Clone)]
pub struct BraidRepresentation<M: Monoidal<Object = usize>> {
    operator: YangBaxterOperator<M>,
    context: M::Context,
}
impl<M: Monoidal<Object = usize>> BraidRepresentation<M> {
    pub fn new(operator: YangBaxterOperator<M>, context: M::Context) -> Self {
        Self { operator, context }
    }
    pub fn operator(&self) -> &YangBaxterOperator<M> {
        &self.operator
    }
    /// The context of the target category.
    pub fn context(&self) -> &M::Context {
        &self.context
    }
}
impl<M: Monoidal<Object = usize>> Functor for BraidRepresentation<M> {
    type Source = Braid;
    type Target = M;
    fn object(&self, strands: &usize) -> Result<usize> {
        Ok(*strands)
    }
    fn map(&self, braid: &Braid) -> Result<M> {
        let n = braid.strands();
        let mut result = M::identity(&n, &self.context)?;
        for g in braid.word() {
            let crossing = if g.positive {
                &self.operator.forward
            } else {
                &self.operator.inverse
            };
            let left = M::identity(&g.position, &self.context)?;
            let right = M::identity(&(n - g.position - 2), &self.context)?;
            let middle = left.beside(crossing, &self.context)?;
            let layer = middle.beside(&right, &self.context)?;
            result = layer.after(&result, &self.context)?;
        }
        Ok(result)
    }
}

/// Quantum trace of the Kauffman representation. It equals (-A^2 - A^-2) times the
/// normalized Kauffman bracket of the braid closure at A = exp(i*pi*power/4).
pub fn kauffman_trace(braid: &Braid, power: u8, limits: EvaluationLimits) -> Result<C> {
    let operator = YangBaxterOperator::kauffman(power, limits)?;
    let matrix = BraidRepresentation::new(operator, limits).map(braid)?;
    let twice = 2 * (power % 4);
    let weights = [
        C::omega(twice).checked_neg()?,
        C::omega(8 - twice).checked_neg()?,
    ];
    let mut trace = C::ZERO;
    for index in 0..1usize << braid.strands() {
        let mut value = matrix.get(index, index).ok_or(Error::ShapeMismatch)?;
        for strand in 0..braid.strands() {
            value = value.checked_mul(weights[index >> strand & 1])?;
        }
        trace = trace.checked_add(value)?;
    }
    Ok(trace)
}
