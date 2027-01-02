// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! All invertible Yang-Baxter operators on F_2^2 (x) F_2^2, up to change of basis.
use super::{LinearContext, LinearMap, YangBaxterOperator};
use crate::{Error, EvaluationLimits, Result, algebra::ring::PrimeField};
use std::collections::BTreeSet;

/// Operators conjugate under g (x) g for g in GL_2(F_2), a group of order six.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GaugeOrbit {
    /// Increasing masks; the first is the canonical representative.
    pub members: Vec<u16>,
    /// Number of g that fix the representative.
    pub stabilizer_order: usize,
}
/// Bit 4i + j of a mask is the entry in row i and column j of a 4 by 4 matrix.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BinaryYangBaxterCensus {
    /// Invertible matrices examined, which is the order of GL_4(F_2).
    pub invertible: usize,
    /// Increasing masks of all invertible solutions of the braid relation.
    pub solutions: Vec<u16>,
    /// A partition of the solutions, ordered by representative.
    pub orbits: Vec<GaugeOrbit>,
}

/// Rows of a square binary matrix; bit j of a row is the entry in column j.
type Rows = Vec<u8>;
fn rows(mask: u16, size: usize) -> Rows {
    let row = |i| (mask >> (size * i)) as u8 & ((1 << size) - 1);
    (0..size).map(row).collect()
}
fn mask(rows: &[u8]) -> u16 {
    let shifted = rows.iter().enumerate();
    shifted.fold(0, |m, (i, &row)| m | u16::from(row) << (4 * i))
}
fn product(a: &[u8], b: &[u8]) -> Rows {
    let row = |&bits: &u8| {
        let chosen = b.iter().enumerate().filter(|(j, _)| bits >> j & 1 == 1);
        chosen.fold(0, |sum, (_, row)| sum ^ row)
    };
    a.iter().map(row).collect()
}
fn kronecker(a: &[u8], b: &[u8]) -> Rows {
    let mut result = vec![];
    for &x in a {
        for &y in b {
            let columns = (0..a.len()).filter(|j| x >> j & 1 == 1);
            result.push(columns.fold(0, |bits, j| bits | y << (j * b.len())));
        }
    }
    result
}
/// Each row must be independent of the rows before it.
fn is_invertible(rows: &Rows) -> bool {
    let mut basis: Vec<u8> = vec![];
    rows.iter().all(|&row| {
        // XOR with a basis element lowers the row exactly when it clears its top bit.
        let rest = basis.iter().fold(row, |r, &b| r.min(r ^ b));
        basis.push(rest);
        rest != 0
    })
}

/// Examine all 65536 matrices. `max_candidates` must allow for all of them, so a
/// result is always complete.
pub fn binary_yang_baxter_census(max_candidates: usize) -> Result<BinaryYangBaxterCensus> {
    if max_candidates < 1 << 16 {
        return Err(Error::EvaluationLimit(Some("max_candidates")));
    }
    let one = rows(0b1001, 2);
    let mut invertible = 0;
    let mut solutions = vec![];
    for candidate in 0..=u16::MAX {
        let r = rows(candidate, 4);
        if !is_invertible(&r) {
            continue;
        }
        invertible += 1;
        let (left, right) = (kronecker(&r, &one), kronecker(&one, &r));
        let triple = |a, b| product(&product(a, b), a);
        if triple(&left, &right) == triple(&right, &left) {
            solutions.push(candidate);
        }
    }
    let group: Vec<_> = (0..16)
        .map(|m| rows(m, 2))
        .filter(is_invertible)
        .map(|g| {
            // The order of g divides six, so g^5 is its inverse.
            let square = product(&g, &g);
            let inverse = product(&product(&square, &square), &g);
            (kronecker(&g, &g), kronecker(&inverse, &inverse))
        })
        .collect();
    let mut remaining: BTreeSet<_> = solutions.iter().copied().collect();
    let mut orbits = vec![];
    while let Some(&first) = remaining.first() {
        let r = rows(first, 4);
        let images = group
            .iter()
            .map(|(g, h)| mask(&product(&product(g, &r), h)));
        let images: Vec<_> = images.collect();
        let members: BTreeSet<_> = images.iter().copied().collect();
        remaining.retain(|m| !members.contains(m));
        orbits.push(GaugeOrbit {
            members: members.into_iter().collect(),
            stabilizer_order: images.iter().filter(|&&m| m == first).count(),
        });
    }
    Ok(BinaryYangBaxterCensus {
        invertible,
        solutions,
        orbits,
    })
}
/// The operator with a given mask, checked by general arithmetic over F_2. Singular
/// matrices give InvalidUnit and other failures InvalidYangBaxterOperator.
pub fn binary_yang_baxter_operator(
    mask: u16,
    limits: EvaluationLimits,
) -> Result<YangBaxterOperator<LinearMap<PrimeField>>> {
    let context = LinearContext::new(PrimeField::new(2)?, 2, limits)?;
    let data: Vec<_> = (0..16).map(|bit| u64::from(mask >> bit & 1)).collect();
    YangBaxterOperator::over_field(LinearMap::new(2, 2, &data, &context)?, &context)
}
