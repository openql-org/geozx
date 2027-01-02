// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! Representations of Galois groups of abelian fields and their local systems over Q.
use super::{
    AbelianField, ComplexEmbedding, LocalFactor, LocalSystem, Monodromy, PartialSum, primes,
};
use crate::error::within;
use crate::{
    Error, EvaluationLimits, Result,
    category::Morphism,
    numeric::Complex64,
    representation::{LinearContext, LinearMap},
};
use std::fmt;

/// A representation of the Galois group of an abelian field F over Q, with one matrix for each
/// group element. Elements are numbered like the sheets of F: a unit modulo n gives the element
/// of the sheet that contains it.
#[derive(Clone)]
pub struct GaloisRepresentation<R: ComplexEmbedding> {
    field: AbelianField,
    maps: Vec<LinearMap<R>>,
    context: LinearContext<R>,
}
// The bound on the elements is not derived through the nested types.
impl<R: ComplexEmbedding + fmt::Debug> fmt::Debug for GaloisRepresentation<R>
where
    R::Element: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut output = f.debug_struct("GaloisRepresentation");
        output.field("field", &self.field);
        output.field("maps", &self.maps).finish()
    }
}
impl<R: ComplexEmbedding + Clone + PartialEq> GaloisRepresentation<R> {
    /// Check that the maps of the sheets respect all products. A wrong number of maps, or maps
    /// that do not form a representation, are an `InvalidLocalSystem`.
    pub fn new(
        field: AbelianField,
        maps: Vec<LinearMap<R>>,
        context: &LinearContext<R>,
    ) -> Result<Self> {
        let n = field.degree();
        if maps.len() != n {
            return Err(Error::InvalidLocalSystem);
        }
        let size = context.size(maps[0].source())?;
        let mut factors = [n, n, size, size, size].into_iter();
        let work = factors.try_fold(1usize, |w, k| w.checked_mul(k));
        let limit = context.limits().max_work;
        within(work, limit, "max_work", Error::EvaluationLimit)?;
        // The first sheet contains the unit one.
        let mut valid = maps[0] == LinearMap::identity(&maps[0].source(), context)?;
        for (g, map) in maps.iter().enumerate() {
            for (h, first) in maps.iter().enumerate() {
                let product = field.act(field.sheets[g][0], h);
                valid &= map.after(first, context)? == maps[product];
            }
        }
        if !valid {
            return Err(Error::InvalidLocalSystem);
        }
        Ok(Self {
            field,
            maps,
            context: context.clone(),
        })
    }
    /// The representation of rank one with the given value for each sheet.
    pub fn character(
        field: AbelianField,
        ring: R,
        values: &[R::Element],
        limits: EvaluationLimits,
    ) -> Result<Self> {
        let context = LinearContext::new(ring, 1, limits)?;
        let maps = values.chunks(1).map(|x| LinearMap::new(1, 1, x, &context));
        Self::new(field, maps.collect::<Result<_>>()?, &context)
    }
    /// The permutations of the sheets. The factors are those of the Dedekind zeta function of
    /// the field.
    pub fn regular(field: AbelianField, ring: R, limits: EvaluationLimits) -> Result<Self> {
        let n = field.degree();
        let context = LinearContext::new(ring, n, limits)?;
        let size = context.size(2)?;
        let integer = |k| context.ring().integer(k);
        let mut maps = vec![];
        for sheet in field.sheets() {
            let mut data = vec![integer(0)?; size];
            for h in 0..n {
                data[field.act(sheet[0], h) * n + h] = integer(1)?;
            }
            maps.push(LinearMap::new(1, 1, &data, &context)?);
        }
        Self::new(field, maps, &context)
    }
    /// The field F.
    pub fn field(&self) -> &AbelianField {
        &self.field
    }
    /// The matrices in the order of the sheets.
    pub fn maps(&self) -> &[LinearMap<R>] {
        &self.maps
    }
    /// The ring, the dimension of V, and the limits.
    pub fn context(&self) -> &LinearContext<R> {
        &self.context
    }
    /// The factor at a prime number p. Its monodromy is the map of `AbelianField::frobenius`,
    /// and its polynomial is det(1 - z A) for the action A of Frobenius on the vectors fixed by
    /// inertia. The ring must contain the mean of the maps of inertia, or the result is an
    /// `UnsupportedCoefficient`.
    pub fn factor(&self, prime: u32) -> Result<LocalFactor<R>> {
        let inertia = self.field.inertia(prime)?;
        let frobenius = self.field.sheets[self.field.frobenius(prime)?][0];
        let forward = &self.maps[self.field.act(frobenius, 0)];
        let back = (0..self.maps.len()).find(|&g| self.field.act(frobenius, g) == 0);
        let back = &self.maps[back.expect("the inverse is an element of the group")];
        // The mean e of inertia projects onto the fixed vectors and commutes with Frobenius, so
        // the product has the polynomial of Frobenius on the fixed vectors.
        let ring = self.context.ring();
        let zero = ring.integer(0)?;
        let mut mean = vec![zero; forward.tensor().data().len()];
        for &i in &inertia {
            let map = &self.maps[self.field.act(frobenius, i)];
            for (total, x) in mean.iter_mut().zip(map.tensor().data()) {
                *total = ring.add(total, x)?;
            }
        }
        for x in &mut mean {
            *x = ring.divide(x, inertia.len() as u32)?;
        }
        let map = LinearMap::new(forward.source(), forward.target(), &mean, &self.context)?;
        let orbit = AbelianField::rationals().orbits_over(prime)?.remove(0);
        let monodromy = Monodromy::new(forward.clone(), back.clone(), &self.context)?;
        LocalFactor::new(orbit, monodromy, &map)
    }
    /// The local system over Q on the orbits of all primes up to `bound`. The bound, plus the
    /// modulus and r^4 for each prime and the rank r, is charged to `max_work`.
    pub fn local_system(&self, bound: u32) -> Result<LocalSystem<R>> {
        let rank = self.context.size(self.maps[0].source())?;
        let limit = self.context.limits().max_work;
        let charge = |primes: usize| {
            let step = rank.checked_pow(4);
            let step = step.and_then(|n| n.checked_add(self.field.modulus as usize));
            let total = step.and_then(|n| n.checked_mul(primes));
            let total = total.and_then(|n| n.checked_add(bound as usize));
            within(total, limit, "max_work", Error::EvaluationLimit)
        };
        charge(0)?;
        let primes = primes(bound);
        charge(primes.len())?;
        let factors = primes.iter().map(|&p| self.factor(p));
        Ok(LocalSystem::from_factors(factors.collect::<Result<_>>()?))
    }
    /// The product of the factors at s over the primes up to `bound`, as an estimate of the
    /// Artin L-function without archimedean factors. For Re s > 1 the tail bounds the distance
    /// to the product over all primes, without rounding errors. Otherwise it is None.
    pub fn l_value(&self, s: Complex64, bound: u32) -> Result<PartialSum> {
        let value = self.local_system(bound)?.euler_product(s)?;
        // The image is finite, so eigenvalues are zero or roots of unity. The logarithms of the
        // missing factors are sums over powers of primes above the bound, which are different
        // integers m, of terms of size at most r m^(-Re s).
        let rank = self.context.size(self.maps[0].source())? as f64;
        let rest = s.re - 1.;
        let logarithm = rank * f64::from(bound.max(1)).powf(-rest) / rest;
        let tail = value.re.hypot(value.im) * logarithm.exp_m1();
        Ok(PartialSum {
            value,
            tail: Some(tail).filter(|t| rest > 0. && t.is_finite()),
        })
    }
}
