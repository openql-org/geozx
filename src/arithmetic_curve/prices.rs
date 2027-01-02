// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! Elementary divisors over Z[zeta], zeta = exp(i pi/4), and the prices that they give.
//!
//! This ring is Euclidean for the absolute norm: a remainder whose coefficients are at most
//! 1/2 in absolute value has norm at most 1/2.
use crate::{Cyclotomic8 as C, Error, EvaluationLimits, Result, tensor_network::Tensor};

/// Valuations of the elementary divisors of a matrix at one finite place of Q(zeta).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlaceDivisors {
    prime: u64,
    ramification: u32,
    residue_degree: u32,
    valuations: Vec<i64>,
}
/// The prices of a nonzero matrix over Z[1/2, zeta] whose rows and columns are at two sites.
/// Prices and heights are base-two logarithms.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CutPrices {
    divisors: Vec<C>,
    places: Vec<PlaceDivisors>,
    height_index: i128,
}

/// x conj(x) = a + b sqrt(2) as (a, b).
fn square(x: C) -> Result<(i128, i128)> {
    let c = x.checked_mul(x.conjugate()?)?.coefficients();
    Ok((c[0], c[1]))
}
/// a^2 - 2 b^2, the norm from Q(sqrt(2)).
fn real_norm((a, b): (i128, i128)) -> Result<i128> {
    let twice = b.checked_mul(b).and_then(|b| b.checked_mul(2));
    let norm = a.checked_mul(a).zip(twice).map(|(a, b)| a - b);
    norm.ok_or(Error::ArithmeticOverflow)
}
/// The absolute norm of an integral element.
fn norm(x: C) -> Result<i128> {
    real_norm(square(x)?)
}
/// A quotient q for which x - q y has a smaller norm than y, and is zero if y divides x.
fn quotient(x: C, y: C) -> Result<C> {
    let (a, b) = square(y)?;
    let size = real_norm((a, b))?;
    // y times this is the norm of y; sqrt(2) = zeta - zeta^3.
    let cofactor = y.conjugate()?.checked_mul(C::new([a, -b, 0, b], 0))?;
    let scaled = x.checked_mul(cofactor)?.coefficients();
    let nearest = scaled.map(|c| {
        let rest = c.rem_euclid(size);
        c.div_euclid(size) + i128::from(rest > size - rest)
    });
    Ok(C::new(nearest, 0))
}
fn subtract_multiple(x: C, q: C, y: C) -> Result<C> {
    x.checked_sub(q.checked_mul(y)?)
}
fn charge(work: &mut usize, amount: usize) -> Result<()> {
    *work = work
        .checked_sub(amount)
        .ok_or(Error::EvaluationLimit(Some("max_work")))?;
    Ok(())
}
/// Position of a nonzero entry of least norm at or after row and column t.
fn least_entry(matrix: &[Vec<C>], t: usize) -> Result<Option<(usize, usize)>> {
    let mut least: Option<(i128, usize, usize)> = None;
    for (r, row) in matrix.iter().enumerate().skip(t) {
        for (c, &x) in row.iter().enumerate().skip(t) {
            if x != C::ZERO {
                let size = norm(x)?;
                if least.is_none_or(|(best, ..)| size < best) {
                    least = Some((size, r, c));
                }
            }
        }
    }
    Ok(least.map(|(_, r, c)| (r, c)))
}
/// Nonzero diagonal entries, each dividing the next, after invertible row and column
/// operations on an integral matrix.
fn elementary_divisors(mut matrix: Vec<Vec<C>>, work: &mut usize) -> Result<Vec<C>> {
    let (height, width) = (matrix.len(), matrix[0].len());
    let mut divisors = vec![];
    while divisors.len() < height.min(width) {
        let t = divisors.len();
        charge(work, (height - t) * (width - t))?;
        let Some((r, c)) = least_entry(&matrix, t)? else {
            break;
        };
        matrix.swap(t, r);
        for row in &mut matrix {
            row.swap(t, c);
        }
        let source = matrix[t].clone();
        let pivot = source[t];
        let mut clean = true;
        for row in &mut matrix[t + 1..] {
            let q = quotient(row[t], pivot)?;
            for (x, &y) in row.iter_mut().zip(&source).skip(t) {
                *x = subtract_multiple(*x, q, y)?;
            }
            clean &= row[t] == C::ZERO;
        }
        // Every remainder left here or below is a smaller pivot for the next round.
        if !clean {
            continue;
        }
        // The pivot is alone in its column, so column operations change row t only.
        for x in &mut matrix[t][t + 1..] {
            *x = subtract_multiple(*x, quotient(*x, pivot)?, pivot)?;
            clean &= *x == C::ZERO;
        }
        if !clean {
            continue;
        }
        let mut failing = None;
        for (r, row) in matrix.iter().enumerate().skip(t + 1) {
            for &x in &row[t + 1..] {
                if subtract_multiple(x, quotient(x, pivot)?, pivot)? != C::ZERO {
                    failing = Some(r);
                }
            }
        }
        let Some(r) = failing else {
            divisors.push(pivot);
            continue;
        };
        // Add row r to row t and reduce the columns; again only row t changes.
        let added = matrix[r].clone();
        for (x, y) in matrix[t].iter_mut().zip(added).skip(t + 1) {
            *x = subtract_multiple(y, quotient(y, pivot)?, pivot)?;
        }
    }
    Ok(divisors)
}
/// For each prime ideal P over an odd prime p, an element outside P that lies in all other
/// primes over p. Its multiples by elements of P are divisible by p. The work is 2 p.
fn complements(p: i128, work: &mut usize) -> Result<Vec<C>> {
    charge(work, usize::try_from(2 * p).unwrap_or(usize::MAX))?;
    let root_of = |value: i128| {
        let root = (1..p).find(|x| (x * x - value) % p == 0);
        root.expect("the residue of p modulo 8 makes this a square")
    };
    // Balanced residues keep later products small.
    let element = |c: [i128; 4]| {
        let balanced = c.map(|x| {
            let r = x.rem_euclid(p);
            if 2 * r > p { r - p } else { r }
        });
        C::new(balanced, 0)
    };
    Ok(match p % 8 {
        1 => {
            // (X^4 + 1) / (X - s) for the four roots s.
            let i = root_of(-1);
            let r = root_of(i);
            let roots = [r, r * i % p, p - r, p - r * i % p];
            roots
                .map(|s| element([s * s % p * s, s * s, s, 1]))
                .to_vec()
        }
        5 => {
            // (X^2 - i)(X^2 + i).
            let i = root_of(-1);
            vec![element([i, 0, 1, 0]), element([-i, 0, 1, 0])]
        }
        residue => {
            // (X^2 + a X + s)(X^2 - a X + s) with a^2 = 2 s.
            let s = if residue == 7 { 1 } else { -1 };
            let a = root_of(2 * s);
            vec![element([s, a, 1, 0]), element([s, -a, 1, 0])]
        }
    })
}
/// The valuation of a nonzero integral element at the prime with this complement.
fn valuation(mut x: C, p: i128, complement: C) -> Result<i64> {
    let mut count = 0;
    loop {
        let product = x.checked_mul(complement)?.coefficients();
        if product.iter().any(|c| c % p != 0) {
            return Ok(count);
        }
        x = C::new(product.map(|c| c / p), 0);
        count += 1;
    }
}
/// Primes dividing a positive integer in ascending order, by trial division. Each divisor
/// that is tried costs one unit of work.
pub(super) fn prime_factors(mut n: i128, work: &mut usize) -> Result<Vec<i128>> {
    let mut primes = vec![];
    if n % 2 == 0 {
        primes.push(2);
        n >>= n.trailing_zeros();
    }
    let mut d = 3;
    while n > 1 {
        charge(work, 1)?;
        if d > n / d {
            d = n;
        }
        if n % d == 0 {
            primes.push(d);
            while n % d == 0 {
                n /= d;
            }
        }
        d += 2;
    }
    Ok(primes)
}
fn flatten(tensor: &Tensor<C>, rows: &[bool]) -> Result<Vec<Vec<C>>> {
    let dimensions = tensor.dimensions();
    if rows.len() != dimensions.len() {
        return Err(Error::InvalidCut);
    }
    let count = |side: bool| -> usize {
        let axes = dimensions.iter().zip(rows);
        axes.filter(|&(_, &s)| s == side).map(|(&d, _)| d).product()
    };
    let mut matrix = vec![vec![C::ZERO; count(false)]; count(true)];
    for (index, &x) in tensor.data().iter().enumerate() {
        let (mut rest, mut at, mut step) = (index, [0, 0], [1, 1]);
        for (&d, &row) in dimensions.iter().zip(rows).rev() {
            let side = usize::from(row);
            at[side] += rest % d * step[side];
            step[side] *= d;
            rest /= d;
        }
        matrix[at[1]][at[0]] = x;
    }
    Ok(matrix)
}
impl CutPrices {
    /// Compute the prices of the flattening whose rows are the axes marked true. A zero
    /// tensor has no height and is an `UnsupportedCoefficient`. `max_entries` bounds the
    /// components, and `max_work` the elimination and the search for prime factors.
    pub fn new(tensor: &Tensor<C>, rows: &[bool], limits: EvaluationLimits) -> Result<Self> {
        if tensor.data().len() > limits.max_entries {
            return Err(Error::EvaluationLimit(Some("max_entries")));
        }
        let mut matrix = flatten(tensor, rows)?;
        let exponents = matrix.iter().flatten().map(|x| x.exponent());
        let bits = exponents.max().unwrap_or(0);
        let mut total = (0i128, 0i128);
        for x in matrix.iter_mut().flatten() {
            let lift = 1i128.checked_shl(bits - x.exponent());
            let lift = lift.filter(|&s| s > 0).ok_or(Error::ArithmeticOverflow)?;
            *x = C::new(x.coefficients(), 0).checked_mul(C::integer(lift))?;
            let (a, b) = square(*x)?;
            let sum = total.0.checked_add(a).zip(total.1.checked_add(b));
            total = sum.ok_or(Error::ArithmeticOverflow)?;
        }
        if total.0 == 0 {
            return Err(Error::UnsupportedCoefficient);
        }
        let mut work = limits.max_work;
        let integral = elementary_divisors(matrix, &mut work)?;
        let norms: Vec<_> = integral.iter().map(|&x| norm(x)).collect::<Result<_>>()?;
        // Two is the fourth power of the only prime over it, up to a unit.
        let shift = 4 * i64::from(bits);
        let at_two = norms.iter().map(|n| i64::from(n.trailing_zeros()) - shift);
        let mut places = vec![PlaceDivisors {
            prime: 2,
            ramification: 4,
            residue_degree: 1,
            valuations: at_two.collect(),
        }];
        // The place over two is listed already.
        let last = norms[norms.len() - 1];
        for p in prime_factors(last >> last.trailing_zeros(), &mut work)? {
            let complements = complements(p, &mut work)?;
            for &complement in &complements {
                let valuations = integral.iter().map(|&x| valuation(x, p, complement));
                places.push(PlaceDivisors {
                    // The work for the complements bounds p.
                    prime: p as u64,
                    ramification: 1,
                    residue_degree: 4 / complements.len() as u32,
                    valuations: valuations.collect::<Result<_>>()?,
                });
            }
        }
        places.retain(|place| place.valuations.iter().any(|&v| v != 0));
        let divisors = integral.iter().map(|x| C::new(x.coefficients(), bits));
        Ok(Self {
            divisors: divisors.collect(),
            places,
            height_index: real_norm(total)? / norms[0],
        })
    }
    /// The rank of the matrix.
    pub fn rank(&self) -> usize {
        self.divisors.len()
    }
    /// The elementary divisors, each dividing the next. They are defined up to units of
    /// `Z[zeta]`.
    pub fn divisors(&self) -> &[C] {
        &self.divisors
    }
    /// The finite places where some elementary divisor is not a unit. At all other finite
    /// places the gap is zero.
    pub fn places(&self) -> &[PlaceDivisors] {
        &self.places
    }
    /// The integer N with projective height log2(N) / 4. It is at least the square of the
    /// rank.
    pub fn height_index(&self) -> i128 {
        self.height_index
    }
    /// The projective height h, with the Frobenius norm at infinity and the largest absolute
    /// value at finite places. It does not change if the matrix is multiplied by a nonzero
    /// scalar.
    pub fn height(&self) -> f64 {
        (self.height_index as f64).log2() / 4.
    }
    /// The geometric price: the distance of the two sites times log2 of the rank.
    pub fn price(&self, distance: f64) -> Result<f64> {
        check(distance, 1.)?;
        finite(distance * (self.rank() as f64).log2())
    }
    /// The sum over all finite places of the gaps, weighted by local degrees.
    pub fn total_gap(&self, distance: f64, scale: f64) -> Result<f64> {
        check(distance, scale)?;
        let mut total = 0.;
        for place in &self.places {
            total += place.local_degree() * place.gap(distance, scale)?;
        }
        finite(total)
    }
    /// The bound scale (h - log2(rank) / 2) for `total_gap` at every distance.
    pub fn gap_bound(&self, scale: f64) -> Result<f64> {
        check(0., scale)?;
        finite(scale * (self.height() - (self.rank() as f64).log2() / 2.))
    }
}
fn check(distance: f64, scale: f64) -> Result<()> {
    if distance.is_finite() && distance >= 0. && scale.is_finite() && scale > 0. {
        return Ok(());
    }
    Err(Error::InvalidScale)
}
fn finite(value: f64) -> Result<f64> {
    if value.is_finite() {
        return Ok(value);
    }
    Err(Error::GeometryOverflow)
}
impl PlaceDivisors {
    /// The rational prime p below the place.
    pub fn prime(&self) -> u64 {
        self.prime
    }
    /// The ramification index e.
    pub fn ramification(&self) -> u32 {
        self.ramification
    }
    /// The residue degree f.
    pub fn residue_degree(&self) -> u32 {
        self.residue_degree
    }
    /// The weight e f / 4 of the place in heights.
    pub fn local_degree(&self) -> f64 {
        f64::from(self.ramification * self.residue_degree) / 4.
    }
    /// Valuations of the elementary divisors, in ascending order. A uniformizer has
    /// valuation one.
    pub fn valuations(&self) -> &[i64] {
        &self.valuations
    }
    /// log2 of the largest absolute value of an entry, with |p| = 1/p.
    pub fn log_norm(&self) -> f64 {
        -self.bits(self.valuations[0])
    }
    /// -log2 of the absolute value of an element with this valuation.
    fn bits(&self, valuation: i64) -> f64 {
        valuation as f64 / f64::from(self.ramification) * (self.prime as f64).log2()
    }
    /// The local price d log2(sum_i |c_i|^(scale/d)) of the elementary divisors c_i at the
    /// distance d. At distance zero it is scale times `log_norm`.
    pub fn price(&self, distance: f64, scale: f64) -> Result<f64> {
        let gap = self.gap(distance, scale)?;
        let geometric = distance * (self.valuations.len() as f64).log2();
        finite(geometric + scale * self.log_norm() - gap)
    }
    /// The geometric price plus scale times `log_norm` minus the local price. It is
    /// nonnegative, and zero if all valuations are equal.
    pub fn gap(&self, distance: f64, scale: f64) -> Result<f64> {
        check(distance, scale)?;
        let first = self.valuations[0];
        let terms = self.valuations.iter().map(|&v| {
            // Equal valuations give one also if scale / distance overflows.
            if v == first {
                1.
            } else {
                (-(scale / distance) * self.bits(v - first)).exp2()
            }
        });
        let mean = terms.sum::<f64>() / self.valuations.len() as f64;
        // Zero rather than a negative zero for equal valuations or coincident sites.
        finite((-distance * mean.log2()).max(0.))
    }
}
