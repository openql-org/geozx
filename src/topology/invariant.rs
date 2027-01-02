// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Kauffman bracket by explicit state sum, and the Jones polynomial.
use super::{LinkDiagram, TopologyLimits};
use crate::error::within;
use crate::{Error, Result, algebra::laurent::Laurent, disjoint_set::Union};
use std::collections::BTreeMap;

/// Bracket in A, normalized to 1 on one circle, with loop value -A^2 - A^-2.
/// It enumerates 2^n states and is a diagram, not a link, invariant.
pub fn kauffman_bracket(link: &LinkDiagram, limits: &TopologyLimits) -> Result<Laurent> {
    let n = link.crossings().len();
    if n + link.free_loops() == 0 {
        // The normalized bracket of the empty link is not a Laurent polynomial.
        return Err(Error::InvalidLinkDiagram);
    }
    let states = u32::try_from(n)
        .ok()
        .and_then(|n| 1usize.checked_shl(n))
        .ok_or(Error::TopologyLimit(None))?;
    let work = states.checked_mul(4 * n + 1);
    within(work, limits.max_work, "max_work", Error::TopologyLimit)?;
    // Number of states with a given count of B smoothings and circles.
    let mut histogram: BTreeMap<(u32, usize), i128> = BTreeMap::new();
    for state in 0..states {
        let mut circles = Union::new(2 * n);
        for (i, c) in link.crossings().iter().enumerate() {
            for (x, y) in c.smoothing(state >> i & 1 == 1) {
                circles.join(x, y);
            }
        }
        let count = (0..2 * n).filter(|&arc| circles.root(arc) == arc).count();
        let key = (state.count_ones(), count + link.free_loops());
        *histogram.entry(key).or_default() += 1;
    }
    let circle = Laurent::new(&[(-1, 2), (-1, -2)])?;
    let mut powers = vec![Laurent::one()];
    let mut result = Laurent::zero();
    for ((b, circles), count) in histogram {
        while powers.len() < circles {
            powers.push(powers[powers.len() - 1].checked_mul(&circle)?);
        }
        let weight = Laurent::monomial(count, n as i64 - 2 * i64::from(b));
        result = result.checked_add(&powers[circles - 1].checked_mul(&weight)?)?;
    }
    Ok(result)
}
/// Jones polynomial in q = t^(1/2), normalized to 1 on the unknot:
/// (-A^3)^(-writhe) times the bracket, at t = A^-4.
pub fn jones_polynomial(link: &LinkDiagram, limits: &TopologyLimits) -> Result<Laurent> {
    let writhe = link.writhe();
    let sign = if writhe % 2 == 0 { 1 } else { -1 };
    let framing = Laurent::monomial(sign, -3 * writhe);
    let normalized = kauffman_bracket(link, limits)?.checked_mul(&framing)?;
    // All exponents are even: every state contributes n modulo two, as does writhe.
    let terms: Vec<_> = normalized.terms().map(|(e, c)| (c, -e / 2)).collect();
    Laurent::new(&terms)
}
