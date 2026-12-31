// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Laurent polynomials in one variable with checked i128 coefficients.
use super::ring::{CyclotomicRing, specialize};
use crate::{Cyclotomic8, Error, Result};
use std::collections::BTreeMap;

/// Zero coefficients are never stored, so structural equality is exact equality.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Laurent {
    terms: BTreeMap<i64, i128>,
}
impl Laurent {
    pub fn zero() -> Self {
        Self::default()
    }
    pub fn one() -> Self {
        Self::monomial(1, 0)
    }
    pub fn monomial(coefficient: i128, exponent: i64) -> Self {
        let mut terms = BTreeMap::new();
        if coefficient != 0 {
            terms.insert(exponent, coefficient);
        }
        Self { terms }
    }
    /// Sum (coefficient, exponent) terms.
    pub fn new(terms: &[(i128, i64)]) -> Result<Self> {
        let mut result = Self::zero();
        for &(coefficient, exponent) in terms {
            result.add_term(coefficient, exponent)?;
        }
        Ok(result)
    }
    fn add_term(&mut self, coefficient: i128, exponent: i64) -> Result<()> {
        let sum = self
            .coefficient(exponent)
            .checked_add(coefficient)
            .ok_or(Error::ArithmeticOverflow)?;
        if sum == 0 {
            self.terms.remove(&exponent);
        } else {
            self.terms.insert(exponent, sum);
        }
        Ok(())
    }
    /// Nonzero (exponent, coefficient) pairs in increasing exponent order.
    pub fn terms(&self) -> impl Iterator<Item = (i64, i128)> + '_ {
        self.terms.iter().map(|(&e, &c)| (e, c))
    }
    pub fn coefficient(&self, exponent: i64) -> i128 {
        self.terms.get(&exponent).copied().unwrap_or(0)
    }
    pub fn checked_add(&self, rhs: &Self) -> Result<Self> {
        let mut result = self.clone();
        for (exponent, coefficient) in rhs.terms() {
            result.add_term(coefficient, exponent)?;
        }
        Ok(result)
    }
    pub fn checked_mul(&self, rhs: &Self) -> Result<Self> {
        let mut result = Self::zero();
        for (e, a) in self.terms() {
            for (f, b) in rhs.terms() {
                result.add_term(
                    a.checked_mul(b).ok_or(Error::ArithmeticOverflow)?,
                    e.checked_add(f).ok_or(Error::ArithmeticOverflow)?,
                )?;
            }
        }
        Ok(result)
    }
    /// Substitute exp(i*pi*power/4), an eighth root of unity, for the variable.
    pub fn evaluate_eighth_root(&self, power: u8) -> Result<Cyclotomic8> {
        // omega has order eight, so exponents reduce before exact powering.
        let mut reduced = Self::zero();
        for (exponent, coefficient) in self.terms() {
            reduced.add_term(coefficient, exponent.rem_euclid(8))?;
        }
        let power = power % 8;
        let (unit, inverse) = (Cyclotomic8::omega(power), Cyclotomic8::omega(8 - power));
        specialize(&reduced, &CyclotomicRing, &unit, &inverse)
    }
}
