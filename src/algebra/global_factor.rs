// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Exact factored normalization for large gate diagrams and rational-angle phases.
use crate::{Cyclotomic8 as C, Error, RationalPhase, Result};
/// sqrt(2)^sqrt2_power * exp(i*pi*phase); never expanded during construction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GlobalFactor {
    pub sqrt2_power: i128,
    pub phase: RationalPhase,
}
impl GlobalFactor {
    pub const ONE: Self = Self {
        sqrt2_power: 0,
        phase: RationalPhase::ZERO,
    };
    pub fn checked_mul(self, other: Self) -> Result<Self> {
        Ok(Self {
            sqrt2_power: self
                .sqrt2_power
                .checked_add(other.sqrt2_power)
                .ok_or(Error::ArithmeticOverflow)?,
            phase: self.phase.checked_add(other.phase)?,
        })
    }
    /// Multiply two coefficients accompanied by this factor. Powers of sqrt(2) move
    /// into the factor only when the direct coefficient product is not representable.
    pub(crate) fn multiply_coefficients(self, left: C, right: C) -> Result<(C, Self)> {
        if let Ok(product) = left.checked_mul(right) {
            return Ok((product, self));
        }
        // A zero operand cannot fail above, so both values are nonzero here.
        let (left, a) = left.split_sqrt_two();
        let (right, b) = right.split_sqrt_two();
        let product = left.checked_mul(right)?;
        let factor = self.checked_mul(Self {
            sqrt2_power: a + b,
            phase: RationalPhase::ZERO,
        })?;
        Ok((product, factor))
    }
    pub fn conjugate(self) -> Self {
        Self {
            sqrt2_power: self.sqrt2_power,
            phase: self.phase.negated(),
        }
    }
    /// Apply after contraction, cancelling dyadic denominators before expansion.
    pub fn apply_to_cyclotomic8(self, value: C) -> Result<C> {
        C::from_phase(self.phase)?;
        if value == C::ZERO {
            return Ok(C::ZERO);
        }
        let adjusted = Self {
            sqrt2_power: self
                .sqrt2_power
                .checked_sub(2 * i128::from(value.exponent()))
                .ok_or(Error::ArithmeticOverflow)?,
            phase: self.phase,
        };
        C::new(value.coefficients(), 0).checked_mul(adjusted.to_cyclotomic8()?)
    }
    pub fn to_cyclotomic8(self) -> Result<C> {
        let mut coefficient = C::from_phase(self.phase)?;
        if self.sqrt2_power.rem_euclid(2) == 1 {
            coefficient = coefficient.checked_mul(C::new([0, 1, 0, -1], 0))?;
        }
        let power = self.sqrt2_power.div_euclid(2);
        if power < 0 {
            let exponent =
                u32::try_from(power.unsigned_abs()).map_err(|_| Error::ArithmeticOverflow)?;
            coefficient.checked_mul(C::new([1, 0, 0, 0], exponent))
        } else if power < 127 {
            coefficient.checked_mul(C::integer(1i128 << (power as u32)))
        } else if power == 127 {
            coefficient
                .checked_neg()?
                .checked_mul(C::integer(i128::MIN))
        } else {
            Err(Error::ArithmeticOverflow)
        }
    }
}
impl Default for GlobalFactor {
    fn default() -> Self {
        Self::ONE
    }
}
