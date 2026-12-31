// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Coefficient rings and base change between them.
//!
//! An invariant is computed once over Z[A, A^-1]; a ring and a unit in it then
//! determine a homomorphism, and hence a specialization at a root of unity or prime.
use super::laurent::Laurent;
use crate::{Cyclotomic8, Error, Result};

/// A commutative ring with unit whose operations are exact or fail.
pub trait Ring {
    type Element: Clone + PartialEq;
    fn integer(&self, value: i128) -> Result<Self::Element>;
    fn add(&self, left: &Self::Element, right: &Self::Element) -> Result<Self::Element>;
    fn mul(&self, left: &Self::Element, right: &Self::Element) -> Result<Self::Element>;
    fn power(&self, base: &Self::Element, mut exponent: u64) -> Result<Self::Element> {
        let mut result = self.integer(1)?;
        let mut square = base.clone();
        while exponent > 0 {
            if exponent & 1 == 1 {
                result = self.mul(&result, &square)?;
            }
            exponent >>= 1;
            if exponent > 0 {
                square = self.mul(&square, &square)?;
            }
        }
        Ok(result)
    }
}

/// Z[1/2, exp(i*pi/4)], the coefficient ring of exact ZX evaluation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CyclotomicRing;
impl Ring for CyclotomicRing {
    type Element = Cyclotomic8;
    fn integer(&self, value: i128) -> Result<Cyclotomic8> {
        Ok(Cyclotomic8::integer(value))
    }
    fn add(&self, left: &Cyclotomic8, right: &Cyclotomic8) -> Result<Cyclotomic8> {
        left.checked_add(*right)
    }
    fn mul(&self, left: &Cyclotomic8, right: &Cyclotomic8) -> Result<Cyclotomic8> {
        left.checked_mul(*right)
    }
}

/// The field with p elements, represented by 0..p, for a prime p below 2^32.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PrimeField {
    modulus: u64,
}
impl PrimeField {
    pub fn new(modulus: u32) -> Result<Self> {
        let modulus = u64::from(modulus);
        let divisors = 2..;
        let composite = divisors
            .take_while(|d| d * d <= modulus)
            .any(|d| modulus.is_multiple_of(d));
        if modulus < 2 || composite {
            return Err(Error::InvalidModulus);
        }
        Ok(Self { modulus })
    }
    pub fn modulus(&self) -> u64 {
        self.modulus
    }
    pub fn invert(&self, value: u64) -> Result<u64> {
        if value.is_multiple_of(self.modulus) {
            return Err(Error::InvalidUnit);
        }
        // Fermat: value^(p-1) = 1.
        self.power(&(value % self.modulus), self.modulus - 2)
    }
    /// Reduce Z[1/2, zeta] at the odd prime ideal sending zeta = exp(i*pi/4) to
    /// `root`, which must satisfy root^4 = -1.
    pub fn reduce(&self, value: Cyclotomic8, root: u64) -> Result<u64> {
        let root = root % self.modulus;
        if self.modulus == 2 || self.power(&root, 4)? != self.modulus - 1 {
            return Err(Error::InvalidUnit);
        }
        let mut sum = 0;
        for coefficient in value.coefficients().into_iter().rev() {
            sum = self.add(&self.mul(&sum, &root)?, &self.integer(coefficient)?)?;
        }
        let half = self.invert(2)?;
        self.mul(&sum, &self.power(&half, u64::from(value.exponent()))?)
    }
}
impl Ring for PrimeField {
    type Element = u64;
    fn integer(&self, value: i128) -> Result<u64> {
        Ok(value.rem_euclid(i128::from(self.modulus)) as u64)
    }
    fn add(&self, left: &u64, right: &u64) -> Result<u64> {
        Ok((left % self.modulus + right % self.modulus) % self.modulus)
    }
    fn mul(&self, left: &u64, right: &u64) -> Result<u64> {
        Ok((left % self.modulus) * (right % self.modulus) % self.modulus)
    }
}

/// Apply the homomorphism Z[A, A^-1] -> R determined by A -> unit.
pub fn specialize<R: Ring>(
    polynomial: &Laurent,
    ring: &R,
    unit: &R::Element,
    inverse: &R::Element,
) -> Result<R::Element> {
    if ring.mul(unit, inverse)? != ring.integer(1)? {
        return Err(Error::InvalidUnit);
    }
    let mut result = ring.integer(0)?;
    for (exponent, coefficient) in polynomial.terms() {
        let base = if exponent < 0 { inverse } else { unit };
        let power = ring.power(base, exponent.unsigned_abs())?;
        result = ring.add(&result, &ring.mul(&power, &ring.integer(coefficient)?)?)?;
    }
    Ok(result)
}
