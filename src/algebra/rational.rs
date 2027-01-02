// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! Exact rational numbers and their field.
use super::{phase::gcd, ring::Ring};
use crate::{Error, Result};

/// A fraction in lowest terms with a positive denominator. Numerator and denominator are at
/// most 2^127 - 1 in absolute value; larger results are an `ArithmeticOverflow`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Rational {
    numerator: i128,
    denominator: i128,
}
impl Rational {
    /// The number zero.
    pub const ZERO: Self = Self {
        numerator: 0,
        denominator: 1,
    };
    /// The number one.
    pub const ONE: Self = Self {
        numerator: 1,
        denominator: 1,
    };
    /// The quotient of two integers, reduced.
    pub fn new(numerator: i128, denominator: i128) -> Result<Self> {
        if denominator == 0 {
            return Err(Error::ZeroDenominator);
        }
        let (n, d) = (numerator.unsigned_abs(), denominator.unsigned_abs());
        let divisor = gcd(n, d);
        let part = |x: u128| i128::try_from(x / divisor).map_err(|_| Error::ArithmeticOverflow);
        let (n, d) = (part(n)?, part(d)?);
        let negative = (numerator < 0) != (denominator < 0);
        Ok(Self {
            numerator: if negative { -n } else { n },
            denominator: d,
        })
    }
    /// An integer.
    pub fn integer(value: i128) -> Result<Self> {
        Self::new(value, 1)
    }
    /// The numerator, with the sign of the number.
    pub fn numerator(self) -> i128 {
        self.numerator
    }
    /// The positive denominator.
    pub fn denominator(self) -> i128 {
        self.denominator
    }
    /// The additive inverse, which always fits.
    pub fn negated(self) -> Self {
        Self {
            numerator: -self.numerator,
            denominator: self.denominator,
        }
    }
    /// The multiplicative inverse. Zero is an `InvalidUnit`.
    pub fn inverse(self) -> Result<Self> {
        if self.numerator == 0 {
            return Err(Error::InvalidUnit);
        }
        Self::new(self.denominator, self.numerator)
    }
    /// The exact sum.
    pub fn checked_add(self, rhs: Self) -> Result<Self> {
        let common = gcd(self.denominator as u128, rhs.denominator as u128) as i128;
        let (left, right) = (rhs.denominator / common, self.denominator / common);
        let left = self.numerator.checked_mul(left);
        let sum = left
            .zip(rhs.numerator.checked_mul(right))
            .and_then(|(a, b)| a.checked_add(b));
        let denominator = self.denominator.checked_mul(rhs.denominator / common);
        let (n, d) = sum.zip(denominator).ok_or(Error::ArithmeticOverflow)?;
        Self::new(n, d)
    }
    /// The exact product. Common factors are cancelled before multiplication.
    pub fn checked_mul(self, rhs: Self) -> Result<Self> {
        let a = Self::new(self.numerator, rhs.denominator)?;
        let b = Self::new(rhs.numerator, self.denominator)?;
        let numerator = a.numerator.checked_mul(b.numerator);
        let denominator = a.denominator.checked_mul(b.denominator);
        let (n, d) = numerator
            .zip(denominator)
            .ok_or(Error::ArithmeticOverflow)?;
        Self::new(n, d)
    }
}

/// The field of rational numbers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RationalField;
impl Ring for RationalField {
    type Element = Rational;
    fn integer(&self, value: i128) -> Result<Rational> {
        Rational::integer(value)
    }
    fn add(&self, left: &Rational, right: &Rational) -> Result<Rational> {
        left.checked_add(*right)
    }
    fn mul(&self, left: &Rational, right: &Rational) -> Result<Rational> {
        left.checked_mul(*right)
    }
}
