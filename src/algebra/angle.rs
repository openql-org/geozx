// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Unwrapped rational multiples of pi; rotations retain their four-pi period.
use crate::{Error, RationalPhase, Result};
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RationalAngle {
    numerator: i128,
    denominator: i128,
}
impl RationalAngle {
    pub const ZERO: Self = Self {
        numerator: 0,
        denominator: 1,
    };
    pub fn new(numerator: i128, denominator: i128) -> Result<Self> {
        if denominator == 0 {
            return Err(Error::ZeroDenominator);
        }
        if numerator == 0 {
            return Ok(Self::ZERO);
        }
        let divisor = crate::phase::gcd(numerator.unsigned_abs(), denominator.unsigned_abs());
        if divisor > i128::MAX as u128 {
            return Ok(Self {
                numerator: 1,
                denominator: 1,
            });
        }
        let mut n = numerator / divisor as i128;
        let mut d = denominator / divisor as i128;
        if d < 0 {
            n = n.checked_neg().ok_or(Error::ArithmeticOverflow)?;
            d = d.checked_neg().ok_or(Error::ArithmeticOverflow)?;
        }
        Ok(Self {
            numerator: n,
            denominator: d,
        })
    }
    pub fn numerator(self) -> i128 {
        self.numerator
    }
    pub fn denominator(self) -> i128 {
        self.denominator
    }
    pub fn phase(self) -> Result<RationalPhase> {
        RationalPhase::new(self.numerator, self.denominator)
    }
    pub fn half(self) -> Result<Self> {
        if self.numerator % 2 == 0 {
            Self::new(self.numerator / 2, self.denominator)
        } else {
            Self::new(
                self.numerator,
                self.denominator
                    .checked_mul(2)
                    .ok_or(Error::ArithmeticOverflow)?,
            )
        }
    }
    pub fn negated(self) -> Result<Self> {
        Self::new(
            self.numerator
                .checked_neg()
                .ok_or(Error::ArithmeticOverflow)?,
            self.denominator,
        )
    }
    pub fn checked_add(self, other: Self) -> Result<Self> {
        let g = crate::phase::gcd(self.denominator as u128, other.denominator as u128) as i128;
        let a = other.denominator / g;
        let b = self.denominator / g;
        let numerator = self
            .numerator
            .checked_mul(a)
            .and_then(|n| {
                other
                    .numerator
                    .checked_mul(b)
                    .and_then(|m| n.checked_add(m))
            })
            .ok_or(Error::ArithmeticOverflow)?;
        Self::new(
            numerator,
            self.denominator
                .checked_mul(a)
                .ok_or(Error::ArithmeticOverflow)?,
        )
    }
}
