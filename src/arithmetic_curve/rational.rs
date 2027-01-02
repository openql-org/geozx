// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! Valuations of rational numbers, the product formula, and heights of rational tensors.
use super::prices::prime_factors;
use crate::{
    Error, EvaluationLimits, Result,
    algebra::{phase::gcd, rational::Rational, ring::PrimeField},
    tensor_network::Tensor,
};

/// A prime p with the valuation of a number at p.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PrimeValuation {
    prime: i128,
    valuation: i64,
}
impl PrimeValuation {
    /// The prime p.
    pub fn prime(&self) -> i128 {
        self.prime
    }
    /// The exponent of p, negative for a prime of the denominator.
    pub fn valuation(&self) -> i64 {
        self.valuation
    }
    /// log2 of the absolute value p^(-valuation).
    pub fn log_absolute_value(&self) -> f64 {
        -(self.valuation as f64) * (self.prime as f64).log2()
    }
}
fn exponent(mut n: i128, p: i128) -> i64 {
    let mut count = 0;
    while n % p == 0 {
        n /= p;
        count += 1;
    }
    count
}
/// The p-adic valuation, or None for zero, whose valuation is infinite. A number p that is
/// not prime is an `InvalidModulus`.
pub fn valuation(x: Rational, prime: u32) -> Result<Option<i64>> {
    PrimeField::new(prime)?;
    let p = i128::from(prime);
    let count = || exponent(x.numerator(), p) - exponent(x.denominator(), p);
    Ok((x != Rational::ZERO).then(count))
}
/// All primes with nonzero valuation, in ascending order. Zero is an
/// `UnsupportedCoefficient`. `max_work` bounds the trial divisors, and a number that is not
/// factored within it is an `EvaluationLimit`.
pub fn prime_valuations(x: Rational, limits: EvaluationLimits) -> Result<Vec<PrimeValuation>> {
    if x == Rational::ZERO {
        return Err(Error::UnsupportedCoefficient);
    }
    let mut work = limits.max_work;
    let mut result = vec![];
    for (n, sign) in [(x.numerator().abs(), 1), (x.denominator(), -1)] {
        for prime in prime_factors(n, &mut work)? {
            result.push(PrimeValuation {
                prime,
                valuation: sign * exponent(n, prime),
            });
        }
    }
    result.sort_unstable_by_key(|v| v.prime);
    Ok(result)
}
/// The exact product of the real absolute value of x and of p^(-valuation) over a list. By
/// the product formula it is one for the list of `prime_valuations`, and a shorter list
/// shows what the missing places contribute. The list may belong to another number.
pub fn absolute_value_product(x: Rational, places: &[PrimeValuation]) -> Result<Rational> {
    let mut product = Rational::new(x.numerator().abs(), x.denominator())?;
    for place in places {
        let p = Rational::integer(place.prime)?;
        let factor = if place.valuation > 0 { p.inverse()? } else { p };
        for _ in 0..place.valuation.unsigned_abs() {
            product = product.checked_mul(factor)?;
        }
    }
    Ok(product)
}

/// The projective heights of a nonzero rational tensor.
///
/// Both use the largest absolute value at every prime. At infinity one uses the largest
/// absolute value, and the other the Frobenius norm. They do not change if the tensor is
/// multiplied by a nonzero rational number, and they add on tensor products. They depend on
/// the basis of every axis.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProjectiveHeight {
    primitive: Vec<i128>,
    sup: i128,
    square: i128,
}
impl ProjectiveHeight {
    /// Compute the primitive coordinates of a tensor. A zero tensor has no height and is an
    /// `UnsupportedCoefficient`. `max_entries` bounds the components.
    pub fn new(tensor: &Tensor<Rational>, limits: EvaluationLimits) -> Result<Self> {
        let data = tensor.data();
        if data.len() > limits.max_entries {
            return Err(Error::EvaluationLimit(Some("max_entries")));
        }
        let overflow = Error::ArithmeticOverflow;
        let mut denominator = 1i128;
        let mut content = 0u128;
        for x in data {
            let d = x.denominator();
            let shared = gcd(denominator as u128, d as u128) as i128;
            denominator = denominator
                .checked_mul(d / shared)
                .ok_or(overflow.clone())?;
            content = gcd(content, x.numerator().unsigned_abs());
        }
        let Some(first) = data.iter().find(|&&x| x != Rational::ZERO) else {
            return Err(Error::UnsupportedCoefficient);
        };
        // For fractions in lowest terms, the lcm of the denominators and the gcd of the
        // numerators give the primitive vector.
        let content = content as i128 * first.numerator().signum();
        let (mut sup, mut square) = (0, 0i128);
        let mut primitive = vec![];
        for x in data {
            let scaled = (x.numerator() / content).checked_mul(denominator / x.denominator());
            let value = scaled.ok_or(overflow.clone())?;
            sup = sup.max(value.abs());
            let next = value.checked_mul(value).and_then(|s| square.checked_add(s));
            square = next.ok_or(overflow.clone())?;
            primitive.push(value);
        }
        Ok(Self {
            primitive,
            sup,
            square,
        })
    }
    /// The coprime integers proportional to the components, with a positive first nonzero
    /// entry.
    pub fn primitive(&self) -> &[i128] {
        &self.primitive
    }
    /// The largest absolute value of a primitive coordinate.
    pub fn sup_index(&self) -> i128 {
        self.sup
    }
    /// The sum of the squares of the primitive coordinates.
    pub fn square_index(&self) -> i128 {
        self.square
    }
    /// log2 of `sup_index`, the height with the largest absolute value at infinity.
    pub fn sup(&self) -> f64 {
        (self.sup as f64).log2()
    }
    /// Half of log2 of `square_index`, the height with the Frobenius norm at infinity. It is
    /// the height of `CutPrices` for the same matrix.
    pub fn euclidean(&self) -> f64 {
        (self.square as f64).log2() / 2.
    }
}
