// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Exact phases: rational multiples of pi modulo 2 pi.
use crate::{Error, Result};

/// Exact multiple of pi, canonical in [0, 2), with positive denominator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RationalPhase {
    numerator: i128,
    denominator: i128,
}
impl RationalPhase {
    pub const ZERO: Self = Self {
        numerator: 0,
        denominator: 1,
    };

    pub(crate) const HALF: Self = Self {
        numerator: 1,
        denominator: 2,
    };
    pub(crate) const ONE: Self = Self {
        numerator: 1,
        denominator: 1,
    };

    pub fn new(numerator: i128, denominator: i128) -> Result<Self> {
        if denominator == 0 {
            return Err(Error::ZeroDenominator);
        }
        let divisor = gcd(numerator.unsigned_abs(), denominator.unsigned_abs());
        // A gcd of 2^127 occurs only with MIN/ MIN or 0/MIN.
        if divisor > i128::MAX as u128 {
            return Ok(if numerator == 0 {
                Self::ZERO
            } else {
                Self {
                    numerator: 1,
                    denominator: 1,
                }
            });
        }
        let mut n = numerator / divisor as i128;
        let mut d = denominator / divisor as i128;
        if d < 0 {
            n = n.checked_neg().ok_or(Error::ArithmeticOverflow)?;
            d = d.checked_neg().ok_or(Error::ArithmeticOverflow)?;
        }
        let period = d.checked_mul(2).ok_or(Error::ArithmeticOverflow)?;
        n = n.rem_euclid(period);
        let g = gcd(n as u128, d as u128) as i128;
        Ok(Self {
            numerator: n / g,
            denominator: d / g,
        })
    }
    pub fn numerator(self) -> i128 {
        self.numerator
    }
    pub fn denominator(self) -> i128 {
        self.denominator
    }
    /// Additive inverse modulo two; canonical phase bounds make negation safe.
    pub fn negated(self) -> Self {
        if self.numerator == 0 {
            return self;
        }
        Self {
            numerator: 2 * self.denominator - self.numerator,
            denominator: self.denominator,
        }
    }
    pub fn checked_add(self, rhs: Self) -> Result<Self> {
        let g = gcd(self.denominator as u128, rhs.denominator as u128) as i128;
        let a = rhs.denominator / g;
        let b = self.denominator / g;
        let n = self
            .numerator
            .checked_mul(a)
            .and_then(|x| rhs.numerator.checked_mul(b).and_then(|y| x.checked_add(y)))
            .ok_or(Error::ArithmeticOverflow)?;
        let d = self
            .denominator
            .checked_mul(a)
            .ok_or(Error::ArithmeticOverflow)?;
        Self::new(n, d)
    }
}
pub(crate) fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

impl Default for RationalPhase {
    fn default() -> Self {
        Self::ZERO
    }
}
