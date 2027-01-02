// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! Local systems on finitely many closed orbits and their finite Euler products.
use super::{ClosedOrbit, ComplexEmbedding, Monodromy};
use crate::{
    Error, Result,
    algebra::ring::Ring,
    numeric::Complex64,
    representation::{LinearMap, power_sums},
};
use std::fmt;

/// A closed orbit, the monodromy A of a local system on it, and det(1 - z A).
#[derive(Clone)]
pub struct LocalFactor<R: Ring> {
    orbit: ClosedOrbit,
    monodromy: Monodromy<R>,
    polynomial: Vec<R::Element>,
}
impl<R: Ring> LocalFactor<R> {
    /// The closed orbit.
    pub fn orbit(&self) -> &ClosedOrbit {
        &self.orbit
    }
    /// The transport once around the orbit.
    pub fn monodromy(&self) -> &Monodromy<R> {
        &self.monodromy
    }
    /// The coefficients of det(1 - z A) from z^0 on, one more than the rank. In a system of a
    /// `GaloisRepresentation`, A is restricted to the vectors that inertia fixes, and the last
    /// coefficients are zero if there are fewer of them.
    pub fn polynomial(&self) -> &[R::Element] {
        &self.polynomial
    }
}
impl<R: Ring + Clone + PartialEq> LocalFactor<R> {
    /// The factor with the polynomial of `map`, which is the monodromy or its restriction to a
    /// summand, extended by zero.
    pub(super) fn new(
        orbit: ClosedOrbit,
        monodromy: Monodromy<R>,
        map: &LinearMap<R>,
    ) -> Result<Self> {
        let polynomial = map.characteristic_polynomial(monodromy.context())?;
        Ok(Self {
            orbit,
            monodromy,
            polynomial,
        })
    }
}
/// A local system of constant rank on a finite union of closed orbits.
#[derive(Clone)]
pub struct LocalSystem<R: Ring> {
    factors: Vec<LocalFactor<R>>,
}
// The bound on the elements is not derived through the nested types.
impl<R: Ring + fmt::Debug> fmt::Debug for LocalSystem<R>
where
    R::Element: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let entries = self.factors.iter().map(|x| (&x.orbit, &x.monodromy));
        f.debug_map().entries(entries).finish()
    }
}
/// A sum over finitely many returns, or a product over finitely many primes.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct PartialSum {
    /// The sum or product of the terms that were evaluated.
    pub value: Complex64,
    /// A bound of the distance to the value with all terms, without rounding errors, or None if
    /// the hypotheses of the bound do not hold.
    pub tail: Option<f64>,
}

impl<R: Ring + Clone + PartialEq> LocalSystem<R> {
    /// The orbits must belong to different places of one field. Orbits over one prime with a
    /// common sheet, and maps over different rings or of different rank, are an
    /// `InvalidLocalSystem`.
    pub fn new(places: Vec<(ClosedOrbit, Monodromy<R>)>) -> Result<Self> {
        let mut factors: Vec<LocalFactor<R>> = vec![];
        for (orbit, monodromy) in places {
            let sheets = |orbit: &ClosedOrbit| orbit.inertia_orbits().concat();
            let clash = factors.iter().any(|known| {
                known.orbit.prime() == orbit.prime()
                    && sheets(&known.orbit)
                        .iter()
                        .any(|s| sheets(&orbit).contains(s))
            });
            let map = monodromy.forward().clone();
            let factor = LocalFactor::new(orbit, monodromy, &map)?;
            let differs = factors.first().is_some_and(|known| {
                known.monodromy.context().ring() != factor.monodromy.context().ring()
                    || known.polynomial.len() != factor.polynomial.len()
            });
            if clash || differs {
                return Err(Error::InvalidLocalSystem);
            }
            factors.push(factor);
        }
        Ok(Self { factors })
    }
    /// The factors must belong to different places and have one ring and one rank.
    pub(super) fn from_factors(factors: Vec<LocalFactor<R>>) -> Self {
        Self { factors }
    }
    /// The orbits with their monodromies, in the given order.
    pub fn factors(&self) -> &[LocalFactor<R>] {
        &self.factors
    }
}
/// The sum of c_k z^k with its first derivative times z. A sum with a relative cancellation
/// beyond 2^-26, and so a zero, is a `NumericalPrecisionLoss`.
fn evaluate_polynomial(coefficients: &[Complex64], z: Complex64) -> Result<[Complex64; 2]> {
    let (mut value, mut derivative, mut size) = (Complex64::ZERO, Complex64::ZERO, 0.);
    let mut power = Complex64::ONE;
    for (k, &c) in coefficients.iter().enumerate() {
        let term = c.checked_mul(power)?;
        let scaled = Complex64::new(term.re * k as f64, term.im * k as f64)?;
        value = value.checked_add(term)?;
        derivative = derivative.checked_add(scaled)?;
        size += term.re.hypot(term.im);
        power = power.checked_mul(z)?;
    }
    if value.re.hypot(value.im) <= size * 2f64.powi(-26) {
        return Err(Error::NumericalPrecisionLoss);
    }
    Ok([value, derivative])
}
fn reciprocal(z: Complex64) -> Result<Complex64> {
    let size = z.re.hypot(z.im);
    Complex64::new(z.re / size / size, -z.im / size / size)
}
fn scale(z: Complex64, factor: f64) -> Result<Complex64> {
    Complex64::new(z.re * factor, z.im * factor)
}
impl<R: ComplexEmbedding + Clone + PartialEq> LocalFactor<R> {
    /// q^(-s) for the period log q.
    fn variable(&self, s: Complex64) -> Result<Complex64> {
        let period = self.orbit.period();
        let angle = -s.im * period;
        let size = (-s.re * period).exp();
        Complex64::new(size * angle.cos(), size * angle.sin())
    }
    fn at(&self, s: Complex64) -> Result<[Complex64; 2]> {
        let ring = self.monodromy.context().ring();
        let coefficients = self.polynomial.iter().map(|c| ring.embed(c));
        evaluate_polynomial(
            &coefficients.collect::<Result<Vec<_>>>()?,
            self.variable(s)?,
        )
    }
    /// The traces of A^j for j from 0 to `rounds`, as complex numbers.
    fn traces(&self, rounds: usize) -> Result<Vec<Complex64>> {
        let context = self.monodromy.context();
        let traces = power_sums(&self.polynomial, rounds, context)?;
        traces.iter().map(|t| context.ring().embed(t)).collect()
    }
}
impl<R: ComplexEmbedding + Clone + PartialEq> LocalSystem<R> {
    /// The finite product L(s) of 1 / det(1 - q^(-s) A) over the orbits, an `f64` estimate. It
    /// is not a completed L-function and has no zeros. At and near a pole the result is a
    /// `NumericalPrecisionLoss`.
    pub fn euler_product(&self, s: Complex64) -> Result<Complex64> {
        let mut product = Complex64::ONE;
        for factor in &self.factors {
            product = product.checked_mul(reciprocal(factor.at(s)?[0])?)?;
        }
        Ok(product)
    }
    /// The negative logarithmic derivative -L'(s) / L(s), in closed form.
    pub fn minus_log_derivative(&self, s: Complex64) -> Result<Complex64> {
        let mut total = Complex64::ZERO;
        for factor in &self.factors {
            // P(z) = det(1 - z A) at z = q^(-s), and the term is -(log q) z P'(z) / P(z).
            let [value, derivative] = factor.at(s)?;
            let quotient = derivative.checked_mul(reciprocal(value)?)?;
            total = total.checked_add(scale(quotient, -factor.orbit.period())?)?;
        }
        Ok(total)
    }
    /// The terms (log q) q^(-j s) tr(A^j) of -L'(s) / L(s) for j from 1 to `rounds`. The tail
    /// is bounded if all monodromies are unitary and the real part of s is positive.
    pub fn minus_log_derivative_series(&self, s: Complex64, rounds: usize) -> Result<PartialSum> {
        let mut value = Complex64::ZERO;
        let mut tail = Some(0.);
        for factor in &self.factors {
            let (period, z) = (factor.orbit.period(), factor.variable(s)?);
            let mut power = Complex64::ONE;
            for trace in &factor.traces(rounds)?[1..] {
                power = power.checked_mul(z)?;
                value = value.checked_add(scale(power.checked_mul(*trace)?, period)?)?;
            }
            // Eigenvalues have absolute value one or zero, so traces are at most the rank.
            let ratio = (-s.re * period).exp();
            let bounded = ratio < 1. && factor.monodromy.is_unitary()?;
            let rank = (factor.polynomial.len() - 1) as f64;
            let rest = rank * period * ratio.powf(rounds as f64 + 1.) / (1. - ratio);
            tail = tail.filter(|_| bounded).map(|t| t + rest);
        }
        Ok(PartialSum { value, tail })
    }
    /// The sum of (log q) q^(-j/2) tr(A^j) h(j log q) over all orbits and j >= 1, for a
    /// function h that vanishes at times above `max_time`. With trivial monodromies these are
    /// the returns in the explicit formula. One more round is evaluated, so that rounding
    /// cannot omit a term.
    pub fn periodic_sum(&self, max_time: f64, h: impl Fn(f64) -> f64) -> Result<Complex64> {
        if !max_time.is_finite() || max_time < 0. {
            return Err(Error::InvalidScale);
        }
        let mut total = Complex64::ZERO;
        for factor in &self.factors {
            let period = factor.orbit.period();
            let rounds = ((max_time / period) as usize).saturating_add(1);
            for (j, trace) in factor.traces(rounds)?.iter().enumerate().skip(1) {
                let time = j as f64 * period;
                let weight = period * (-time / 2.).exp() * h(time);
                total = total.checked_add(scale(*trace, weight)?)?;
            }
        }
        Ok(total)
    }
}
