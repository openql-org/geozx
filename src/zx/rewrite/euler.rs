// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Exact change between the two Euler forms of a one-qubit unitary with rational phases.
use crate::{Error, RationalPhase as Phase, Result, phase::gcd};
use std::collections::BTreeMap;
use std::f64::consts::PI;

/// Largest order of the roots of unity in an exact comparison.
const MAX_ORDER: i128 = 1 << 32;
/// Largest order proposed by the solver. Nonzero numbers there are far above the rounding
/// errors of f64, so that rounding to the grid is reliable.
const MAX_GRID: i128 = 1 << 18;

/// The unitary to be written as X(b1), Z(b2), X(b3) in order of application.
#[derive(Clone, Copy)]
pub(super) enum Form {
    /// Z(a1), X(a2), Z(a3).
    Zxz([Phase; 3]),
    /// Z(a1), H, Z(a2).
    Zhz([Phase; 2]),
}
/// Integer combination of powers of one root of unity: coefficients and exponents.
type Sum = Vec<(i128, i128)>;

/// An order divisible by eight such that all phases are powers of exp(2 pi i / order).
fn common_order(phases: &[Phase], limit: i128) -> Result<i128> {
    let mut order = 8;
    for phase in phases {
        // Twice a denominator above the limit would exceed it, and may overflow.
        if phase.denominator() > limit {
            return Err(Error::EvaluationLimit(None));
        }
        let own = 2 * phase.denominator();
        order *= own / gcd(order as u128, own as u128) as i128;
        if order > limit {
            return Err(Error::EvaluationLimit(None));
        }
    }
    Ok(order)
}
fn exponent(phase: Phase, order: i128) -> i128 {
    phase.numerator() * (order / (2 * phase.denominator()))
}
/// Whether a sum is zero for a primitive root of the given order N. The product of
/// 1 - x^(N/p) over the primes p dividing N is zero exactly at the other N-th roots, so
/// the sum is zero if and only if its product with it is zero modulo x^N - 1.
fn vanishes(sum: Sum, order: i128) -> bool {
    let mut terms = BTreeMap::new();
    for (c, e) in sum {
        *terms.entry(e.rem_euclid(order)).or_insert(0) += c;
    }
    let (mut rest, mut p) = (order, 2);
    while rest > 1 {
        if p * p > rest {
            p = rest;
        }
        if rest % p == 0 {
            for (e, c) in terms.clone() {
                *terms.entry((e + order / p) % order).or_insert(0) -= c;
            }
        }
        while rest % p == 0 {
            rest /= p;
        }
        p += 1;
    }
    terms.values().all(|&c| c == 0)
}
/// Four times the matrix, as rows of output bits and columns of input bits.
fn matrix(form: Form, order: i128) -> [Sum; 4] {
    match form {
        Form::Zxz(phases) => {
            let [a, b, c] = phases.map(|p| exponent(p, order));
            [
                vec![(2, 0), (2, b)],
                vec![(2, a), (-2, a + b)],
                vec![(2, c), (-2, b + c)],
                vec![(2, a + c), (2, a + b + c)],
            ]
        }
        Form::Zhz(phases) => {
            let [a, b] = phases.map(|p| exponent(p, order));
            // sqrt(2) is the sum of the two primitive eighth roots next to one.
            let entry = |sign, e| vec![(sign, e + order / 8), (sign, e - order / 8)];
            [entry(2, 0), entry(2, a), entry(2, b), entry(-2, a + b)]
        }
    }
}
/// Whether the form equals exp(i gamma) X(b3) Z(b2) X(b1).
pub(super) fn certify(form: Form, beta: [Phase; 3], gamma: Phase) -> Result<bool> {
    let phases = match &form {
        Form::Zxz(phases) => &phases[..],
        Form::Zhz(phases) => phases,
    };
    let order = common_order(&[phases, &beta, &[gamma]].concat(), MAX_ORDER)?;
    let [b1, b2, b3] = beta.map(|p| exponent(p, order));
    let gamma = exponent(gamma, order);
    let sums = matrix(form, order).into_iter().enumerate();
    Ok(sums.into_iter().all(|(at, mut sum)| {
        let (row, column) = (at / 2, at % 2);
        // Twice X(b) has the entries 1 + exp(i b) and 1 - exp(i b).
        for path in 0..8 {
            let [k, u, v] = [path / 4, path / 2 % 2, path % 2];
            let odd = (u * (row ^ k) + v * (k ^ column)) % 2;
            let shift = k as i128 * b2 + u as i128 * b3 + v as i128 * b1;
            sum.push((2 * odd as i128 - 1, gamma + shift));
        }
        vanishes(sum, order)
    }))
}
/// Phases b1, b2, b3 and gamma of the closed formula, if they are rational.
///
/// Let N be the order for the given phases. The squares of exp(i b1) and exp(i b3) and
/// the sum of exp(i b2) and its inverse lie in the N-th cyclotomic field, so rational
/// phases are multiples of 2 pi / (6 N). Rounding only proposes a candidate; `certify`
/// decides.
///
/// `turned` adds 2 pi to the last given phase. This changes the result only if one of the
/// two numbers of the formula is zero, because the argument of zero is fixed.
pub(super) fn solve(form: Form, turned: bool) -> Result<([Phase; 3], Phase)> {
    let (phases, middle) = match &form {
        Form::Zxz(phases) => (&phases[..], phases[1]),
        Form::Zhz(phases) => (&phases[..], Phase::ONE),
    };
    let order = common_order(phases, MAX_GRID / 6)?;
    let angle = |p: Phase| PI * p.numerator() as f64 / p.denominator() as f64;
    let turn = if turned { 2. * PI } else { 0. };
    let (first, last) = (angle(phases[0]), angle(phases[phases.len() - 1]) + turn);
    let (plus, minus) = ((first + last) / 2., (first - last) / 2.);
    // Real and imaginary parts of the two numbers in the formula.
    let (sin, cos) = (angle(middle) / 2.).sin_cos();
    let [z, w] = match form {
        Form::Zxz(_) => [
            [cos * plus.cos(), sin * minus.cos()],
            [cos * plus.sin(), -sin * minus.sin()],
        ],
        Form::Zhz(_) => [[-plus.sin(), minus.cos()], [plus.cos(), -minus.sin()]],
    };
    // They are zero exactly when a sum of matrix entries is; their arguments are then 0.
    let entries = matrix(form, order);
    let polar = |[re, im]: [f64; 2], signs: [i128; 4]| {
        let signed = entries.iter().zip(signs);
        let sum = signed.flat_map(|(s, sign)| s.iter().map(move |&(c, e)| (sign * c, e)));
        if vanishes(sum.collect(), order) {
            (0., 0.)
        } else {
            (re.hypot(im), im.atan2(re))
        }
    };
    let (z, arg_z) = polar(z, [1; 4]);
    let (w, arg_w) = polar(w, [1, -1, 1, -1]);
    let second = 2. * w.atan2(z);
    let grid = 3 * order;
    let round = |x: f64| Phase::new((x / PI * grid as f64).round() as i128, grid);
    let beta = [round(arg_z + arg_w)?, round(second)?, round(arg_z - arg_w)?];
    let gamma = round(plus - arg_z + (angle(middle) - second) / 2.)?;
    if certify(form, beta, gamma)? {
        Ok((beta, gamma))
    } else {
        Err(Error::UnsupportedPhase)
    }
}
