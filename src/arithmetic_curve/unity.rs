// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! Roots of unity among the zeros of a polynomial over Z[1/2, exp(i pi/4)].
use crate::{Cyclotomic8, Error, RationalPhase, Result};

/// Coefficients in the basis 1, zeta, zeta^2, zeta^3 for zeta = exp(i pi/4).
type Integer = [i128; 4];

/// Distinct prime divisors of n, and the number of units modulo n.
fn prime_divisors(n: usize) -> (Vec<usize>, usize) {
    let (mut rest, mut units, mut primes) = (n, n, vec![]);
    let mut p = 2;
    while rest > 1 {
        if rest.is_multiple_of(p) {
            primes.push(p);
            units -= units / p;
            while rest.is_multiple_of(p) {
                rest /= p;
            }
        }
        p += 1;
    }
    (primes, units)
}
/// The value at x = exp(2 pi i a / m), as a sum of powers of exp(2 pi i / m), for m divisible
/// by eight.
fn value(polynomial: &[Integer], a: usize, m: usize) -> Result<Vec<i128>> {
    let mut powers = vec![0i128; m];
    for (k, coefficient) in polynomial.iter().enumerate() {
        for (t, &c) in coefficient.iter().enumerate() {
            let entry = &mut powers[(t * (m / 8) + a * k) % m];
            *entry = entry.checked_add(c).ok_or(Error::ArithmeticOverflow)?;
        }
    }
    Ok(powers)
}
/// Whether a sum of powers of exp(2 pi i / m) is zero. The product of 1 - x^(m/p) over the
/// primes p that divide m is zero at the other m-th roots of unity and not at the primitive
/// ones. So it annihilates the sum modulo x^m - 1 exactly if the sum vanishes at all primitive
/// roots, which are conjugate.
fn is_zero(mut powers: Vec<i128>, primes: &[usize]) -> Result<bool> {
    let m = powers.len();
    for p in primes {
        let shifted = (0..m).map(|k| powers[k].checked_sub(powers[(k + m - m / p) % m]));
        powers = shifted
            .collect::<Option<_>>()
            .ok_or(Error::ArithmeticOverflow)?;
    }
    Ok(powers.iter().all(|&x| x == 0))
}
/// The derivative of order j + 1 divided by (j + 1)!, from that of order j divided by j!.
fn derivative(polynomial: &[Integer], order: i128) -> Result<Vec<Integer>> {
    let mut next = vec![];
    for (k, coefficient) in (1..).zip(&polynomial[1..]) {
        let mut entry = *coefficient;
        for c in &mut entry {
            // The quotient is an integer: a binomial coefficient times the first coefficient.
            *c = c.checked_mul(k).ok_or(Error::ArithmeticOverflow)? / (order + 1);
        }
        next.push(entry);
    }
    Ok(next)
}
/// The phases of all zeros with multiplicity, in ascending order from 0 to 2 pi, for a monic
/// polynomial with the constant coefficient first. A zero that is not a root of unity is an
/// `UnsupportedPhase`.
///
/// A zero of degree at most n over Q(zeta) that is a root of unity lies in the field of the
/// m-th roots of unity for a multiple m of eight with at most 4 n units. Since m is at most
/// 2 u^2 for u units, the search is finite. The tested exponents, multiplied by m and by the
/// degree, are charged to `max_work`.
pub(super) fn phases(polynomial: &[Cyclotomic8], max_work: usize) -> Result<Vec<RationalPhase>> {
    let degree = polynomial.len() - 1;
    let exponent = polynomial.iter().map(|c| c.exponent()).max();
    let exponent = exponent.expect("a monic polynomial has a coefficient");
    let scaled = polynomial.iter().map(|c| {
        let scale = 2i128.checked_pow(exponent - c.exponent())?;
        let [a, b, c, d] = c.coefficients().map(|x| x.checked_mul(scale));
        Some([a?, b?, c?, d?])
    });
    let scaled: Option<Vec<Integer>> = scaled.collect();
    let mut derivatives = vec![scaled.ok_or(Error::ArithmeticOverflow)?];
    let mut work = max_work;
    let mut found: Vec<(usize, usize)> = vec![];
    let largest = degree.saturating_mul(degree).saturating_mul(32);
    for m in (8..=largest).step_by(8) {
        if found.len() == degree {
            break;
        }
        let (primes, units) = prime_divisors(m);
        let cost = if units <= 4 * degree {
            m.saturating_mul(m).saturating_mul(degree)
        } else {
            m
        };
        work = work
            .checked_sub(cost)
            .ok_or(Error::EvaluationLimit(Some("max_work")))?;
        if units > 4 * degree {
            continue;
        }
        for a in 0..m {
            // Smaller multiples of eight have already given the other exponents.
            if primes
                .iter()
                .any(|p| a % p == 0 && (m / p).is_multiple_of(8))
            {
                continue;
            }
            for order in 0.. {
                if order == derivatives.len() {
                    derivatives.push(derivative(&derivatives[order - 1], order as i128 - 1)?);
                }
                if !is_zero(value(&derivatives[order], a, m)?, &primes)? {
                    break;
                }
                found.push((a, m));
            }
        }
    }
    if found.len() < degree {
        return Err(Error::UnsupportedPhase);
    }
    found.sort_by_key(|&(a, m)| (a as u128 * (1 << 64)) / m as u128);
    let phases = found
        .iter()
        .map(|&(a, m)| RationalPhase::new(2 * a as i128, m as i128));
    phases.collect()
}
