// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! Errors of rational approximations at the places of Q, and residues modulo prime powers.
use super::valuation;
use crate::{
    Error, EvaluationLimits, Result,
    algebra::{
        rational::{Rational, RationalField},
        ring::{PrimeField, Ring},
    },
    tensor_network::Tensor,
};

/// A norm on rational tensors in their fixed basis, at one place of Q.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LocalNorm {
    /// The largest p-adic absolute value of a component, for a prime p.
    Prime(u32),
    /// The largest real absolute value of a component.
    RealSup,
    /// The Frobenius norm at the real place.
    RealEuclidean,
}
/// The quotient e of the norm of a difference by the norm of the approximated tensor.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RelativeError {
    power: Rational,
    exponent: u8,
}
impl LocalNorm {
    /// The norm, or its square for `RealEuclidean`.
    fn power(self, entries: impl Iterator<Item = Result<Rational>>) -> Result<Rational> {
        let mut total = Rational::ZERO;
        for x in entries {
            let x = x?;
            total = match self {
                Self::Prime(p) => larger(total, prime_absolute_value(x, p)?)?,
                Self::RealSup if x.numerator() < 0 => larger(total, x.negated())?,
                Self::RealSup => larger(total, x)?,
                Self::RealEuclidean => total.checked_add(x.checked_mul(x)?)?,
            };
        }
        Ok(total)
    }
}
fn larger(a: Rational, b: Rational) -> Result<Rational> {
    let difference = a.checked_add(b.negated())?;
    Ok(if difference.numerator() < 0 { b } else { a })
}
/// The exact absolute value p^(-valuation), and zero for zero.
pub fn prime_absolute_value(x: Rational, prime: u32) -> Result<Rational> {
    let Some(valuation) = valuation(x, prime)? else {
        return Ok(Rational::ZERO);
    };
    let p = Rational::integer(i128::from(prime))?;
    let base = if valuation > 0 { p.inverse()? } else { p };
    RationalField.power(&base, valuation.unsigned_abs())
}
/// The error of `approximation` relative to a nonzero `tensor` of the same shape. The scale of
/// the approximation is fixed: this is not a distance between projective classes. A zero
/// tensor is an `UnsupportedCoefficient`.
pub fn relative_error(
    tensor: &Tensor<Rational>,
    approximation: &Tensor<Rational>,
    norm: LocalNorm,
    limits: EvaluationLimits,
) -> Result<RelativeError> {
    if tensor.dimensions() != approximation.dimensions() {
        return Err(Error::ShapeMismatch);
    }
    if tensor.data().len() > limits.max_entries {
        return Err(Error::EvaluationLimit(Some("max_entries")));
    }
    let size = norm.power(tensor.data().iter().map(|&x| Ok(x)))?;
    if size == Rational::ZERO {
        return Err(Error::UnsupportedCoefficient);
    }
    let pairs = tensor.data().iter().zip(approximation.data());
    let difference = norm.power(pairs.map(|(x, y)| x.checked_add(y.negated())))?;
    Ok(RelativeError {
        power: difference.checked_mul(size.inverse()?)?,
        exponent: if norm == LocalNorm::RealEuclidean {
            2
        } else {
            1
        },
    })
}
impl RelativeError {
    /// The exact number e^k with the exponent k, which is 2 for `RealEuclidean` and 1
    /// otherwise.
    pub fn power(&self) -> (Rational, u8) {
        (self.power, self.exponent)
    }
    /// The precision -log2(e), or None for an exact match, where it is infinite. It is
    /// negative if the error is larger than the tensor.
    pub fn bits(&self) -> Option<f64> {
        let log = |n: i128| (n as f64).log2();
        let bits = log(self.power.denominator()) - log(self.power.numerator());
        (self.power != Rational::ZERO).then(|| bits / f64::from(self.exponent))
    }
    /// The precision for each of `copies` tensor factors. No copies are an `InvalidScale`.
    pub fn bits_per_copy(&self, copies: u32) -> Result<Option<f64>> {
        if copies == 0 {
            return Err(Error::InvalidScale);
        }
        Ok(self.bits().map(|bits| bits / f64::from(copies)))
    }
    /// Decide e <= 2^(-bits) exactly.
    pub fn is_within(&self, bits: Rational) -> Result<bool> {
        // For bits = n/m and w = e^k this is w^m <= 2^(-n k).
        let root = u64::try_from(bits.denominator()).map_err(|_| Error::ArithmeticOverflow)?;
        let w = RationalField.power(&self.power, root)?;
        let shift = bits.numerator().checked_mul(i128::from(self.exponent));
        let shift = shift.ok_or(Error::ArithmeticOverflow)?;
        let times = |n: i128| {
            let scale = u32::try_from(shift.unsigned_abs()).ok();
            let scale = scale.and_then(|s| 2i128.checked_pow(s));
            scale.and_then(|s| s.checked_mul(n))
        };
        // A product outside the range is larger than every stored number.
        Ok(if w == Rational::ZERO {
            true
        } else if shift >= 0 {
            times(w.numerator()).is_some_and(|n| n <= w.denominator())
        } else {
            times(w.denominator()).is_none_or(|d| w.numerator() <= d)
        })
    }
}
/// The residue of x modulo p^digits, from 0 on. If p divides the denominator, x is an
/// `UnsupportedCoefficient`. No digits are an `InvalidScale`, and a modulus from 2^63 on is an
/// `ArithmeticOverflow`.
pub fn residue(x: Rational, prime: u32, digits: u32) -> Result<i128> {
    PrimeField::new(prime)?;
    if digits == 0 {
        return Err(Error::InvalidScale);
    }
    let p = i128::from(prime);
    let modulus = p.checked_pow(digits).filter(|&m| m < 1 << 63);
    let modulus = modulus.ok_or(Error::ArithmeticOverflow)?;
    if x.denominator() % p == 0 {
        return Err(Error::UnsupportedCoefficient);
    }
    // Euclid's algorithm with s * denominator = r modulo p^digits.
    let (mut r, mut s) = ([modulus, x.denominator() % modulus], [0, 1]);
    while r[1] != 0 {
        let quotient = r[0] / r[1];
        r = [r[1], r[0] - quotient * r[1]];
        s = [s[1], s[0] - quotient * s[1]];
    }
    let numerator = x.numerator().rem_euclid(modulus);
    Ok((numerator * s[0].rem_euclid(modulus)) % modulus)
}
