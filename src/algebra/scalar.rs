// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Exact scalars in Z[1/2, exp(i pi/4)], the coefficients of Clifford+T diagrams.
use crate::{Error, RationalPhase, Result};

/// Exact element of Z[1/2, omega], omega^4 = -1.
/// Canonical coefficients / 2^exponent, with common factors of two removed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Cyclotomic8 {
    coefficients: [i128; 4],
    exponent: u32,
}
impl Cyclotomic8 {
    pub const ZERO: Self = Self {
        coefficients: [0; 4],
        exponent: 0,
    };
    pub const ONE: Self = Self {
        coefficients: [1, 0, 0, 0],
        exponent: 0,
    };
    pub fn new(mut coefficients: [i128; 4], mut exponent: u32) -> Self {
        if coefficients == [0; 4] {
            return Self::ZERO;
        }
        while exponent > 0 && coefficients.iter().all(|c| c % 2 == 0) {
            for c in &mut coefficients {
                *c /= 2;
            }
            exponent -= 1;
        }
        Self {
            coefficients,
            exponent,
        }
    }
    pub fn integer(value: i128) -> Self {
        Self::new([value, 0, 0, 0], 0)
    }
    pub fn coefficients(self) -> [i128; 4] {
        self.coefficients
    }
    pub fn exponent(self) -> u32 {
        self.exponent
    }
    pub fn omega(power: u8) -> Self {
        let power = power % 8;
        let mut c = [0; 4];
        c[(power % 4) as usize] = if power < 4 { 1 } else { -1 };
        Self::new(c, 0)
    }
    pub fn inv_sqrt_two() -> Self {
        Self::new([0, 1, 0, -1], 1)
    }
    pub fn from_phase(phase: RationalPhase) -> Result<Self> {
        // The reduced denominator must divide 4; no overflowing 4*n test.
        let d = phase.denominator();
        if 4 % d != 0 {
            return Err(Error::UnsupportedPhase);
        }
        Ok(Self::omega((phase.numerator() * (4 / d)) as u8))
    }
    pub fn checked_neg(self) -> Result<Self> {
        let mut c = self.coefficients;
        for x in &mut c {
            *x = x.checked_neg().ok_or(Error::ArithmeticOverflow)?;
        }
        Ok(Self::new(c, self.exponent))
    }
    fn scale(c: i128, shift: u32) -> Result<i128> {
        if c == 0 {
            return Ok(0);
        }
        // checked_shl alone does not detect lost high bits.
        if shift == 127 && c == -1 {
            return Ok(i128::MIN);
        }
        if shift >= 127 {
            return Err(Error::ArithmeticOverflow);
        }
        c.checked_mul(1i128 << shift)
            .ok_or(Error::ArithmeticOverflow)
    }
    pub fn checked_add(self, rhs: Self) -> Result<Self> {
        let e = self.exponent.max(rhs.exponent);
        let mut c = [0; 4];
        for (j, x) in c.iter_mut().enumerate() {
            *x = Self::scale(self.coefficients[j], e - self.exponent)?
                .checked_add(Self::scale(rhs.coefficients[j], e - rhs.exponent)?)
                .ok_or(Error::ArithmeticOverflow)?;
        }
        Ok(Self::new(c, e))
    }
    pub fn checked_sub(self, rhs: Self) -> Result<Self> {
        self.checked_add(rhs.checked_neg()?)
    }
    pub fn checked_mul(self, rhs: Self) -> Result<Self> {
        if self == Self::ZERO || rhs == Self::ZERO {
            return Ok(Self::ZERO);
        }
        let mut e = self
            .exponent
            .checked_add(rhs.exponent)
            .ok_or(Error::ArithmeticOverflow)?;
        let mut left = self.coefficients;
        let mut right = rhs.coefficients;
        // Cancel available dyadic denominators before coefficient products grow.
        for coefficients in [&mut left, &mut right] {
            while e > 0 && coefficients.iter().all(|c| c % 2 == 0) {
                for c in coefficients.iter_mut() {
                    *c /= 2;
                }
                e -= 1;
            }
        }
        let mut c = [0i128; 4];
        for (i, a) in left.into_iter().enumerate() {
            for (j, b) in right.into_iter().enumerate() {
                let v = a.checked_mul(b).ok_or(Error::ArithmeticOverflow)?;
                let k = (i + j) % 4;
                c[k] = if i + j < 4 {
                    c[k].checked_add(v)
                } else {
                    c[k].checked_sub(v)
                }
                .ok_or(Error::ArithmeticOverflow)?;
            }
        }
        Ok(Self::new(c, e))
    }
    /// Return (odd, p) with self = odd * sqrt(2)^p, where odd has exponent zero and
    /// is not divisible by sqrt(2). The value must be nonzero.
    pub(crate) fn split_sqrt_two(self) -> (Self, i128) {
        let mut c = self.coefficients;
        let mut power = -2 * i128::from(self.exponent);
        // c / sqrt(2) = c * (omega - omega^3) / 2 is integral exactly when the
        // coefficients two places apart have equal parity. Floor halves cannot overflow.
        while (c[0] ^ c[2]) & 1 == 0 && (c[1] ^ c[3]) & 1 == 0 {
            let odd = [c[0] & 1, c[1] & 1];
            let half = c.map(|x| x >> 1);
            c = [
                half[1] - half[3],
                half[0] + half[2] + odd[0],
                half[1] + half[3] + odd[1],
                half[2] - half[0],
            ];
            power += 1;
        }
        (Self::new(c, 0), power)
    }
    pub fn conjugate(self) -> Result<Self> {
        let c = self.coefficients;
        Ok(Self::new(
            [
                c[0],
                c[3].checked_neg().ok_or(Error::ArithmeticOverflow)?,
                c[2].checked_neg().ok_or(Error::ArithmeticOverflow)?,
                c[1].checked_neg().ok_or(Error::ArithmeticOverflow)?,
            ],
            self.exponent,
        ))
    }
}
impl Default for Cyclotomic8 {
    fn default() -> Self {
        Self::ZERO
    }
}
