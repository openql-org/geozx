// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Finite group presentations and exact counts of homomorphisms to finite groups.
use super::{free_group::FreeWord, ring::PrimeField};
use crate::error::within;
use crate::{Error, Result};

/// Structural equality compares presentations, not isomorphism of groups.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Presentation {
    generators: usize,
    relators: Vec<FreeWord>,
}
impl Presentation {
    pub fn new(generators: usize, relators: Vec<FreeWord>) -> Result<Self> {
        let letters = relators.iter().flat_map(FreeWord::letters);
        if letters.into_iter().any(|l| l.generator >= generators) {
            return Err(Error::InvalidPresentation);
        }
        Ok(Self {
            generators,
            relators,
        })
    }
    pub fn generators(&self) -> usize {
        self.generators
    }
    pub fn relators(&self) -> &[FreeWord] {
        &self.relators
    }
    /// Number of homomorphisms to the symmetric group on `degree` points, an
    /// isomorphism invariant. Every assignment is enumerated; the letter operations
    /// are bounded by max_work before the search starts.
    pub fn count_symmetric_homomorphisms(&self, degree: usize, max_work: usize) -> Result<usize> {
        let mut order = 1usize;
        for k in 2..=degree {
            order = order.checked_mul(k).ok_or(Error::TopologyLimit(None))?;
        }
        let assignments = self.assignments(order, degree.max(1), max_work)?;
        let group: Vec<(Vec<usize>, Vec<usize>)> = permutations(degree)
            .into_iter()
            .map(|p| {
                let mut inverse = vec![0; degree];
                for (i, &image) in p.iter().enumerate() {
                    inverse[image] = i;
                }
                (p, inverse)
            })
            .collect();
        Ok(self.count(order, assignments, |choice, relator| {
            (0..degree).all(|point| {
                let mut image = point;
                for letter in relator.letters() {
                    let (forward, inverse) = &group[choice[letter.generator]];
                    image = if letter.inverse { inverse } else { forward }[image];
                }
                image == point
            })
        }))
    }
    /// Number of homomorphisms to SL_2(F_p), an isomorphism invariant. These are the
    /// F_p-points of the representation scheme. They are neither conjugacy classes nor
    /// points of the character variety. Every assignment is enumerated; the matrix
    /// products are bounded by max_work before the search starts.
    pub fn count_sl2_homomorphisms(&self, field: &PrimeField, max_work: usize) -> Result<usize> {
        let p = field.modulus();
        let order = p.checked_mul(p * p - 1);
        let order = order.and_then(|n| usize::try_from(n).ok());
        let order = order.ok_or(Error::TopologyLimit(None))?;
        let assignments = self.assignments(order, 1, max_work)?;
        let mut group = Vec::with_capacity(order);
        for (a, b, c) in (0..p * p * p).map(|n| (n / p / p, n / p % p, n % p)) {
            let product = (b * c + 1) % p;
            if a != 0 {
                group.push([a, b, c, product * field.invert(a)? % p]);
            } else if product == 0 {
                group.extend((0..p).map(|d| [a, b, c, d]));
            }
        }
        // p^3 fits in 64 bits, so no sum of two products overflows.
        Ok(self.count(order, assignments, |choice, relator| {
            let mut m = [1, 0, 0, 1];
            for letter in relator.letters() {
                let mut g = group[choice[letter.generator]];
                if letter.inverse {
                    // The determinant is one, so the inverse is the adjugate.
                    g = [g[3], (p - g[1]) % p, (p - g[2]) % p, g[0]];
                }
                let entry = |i: usize, j: usize| (m[i] * g[j] + m[i + 1] * g[j + 2]) % p;
                m = [entry(0, 0), entry(0, 1), entry(2, 0), entry(2, 1)];
            }
            m == [1, 0, 0, 1]
        }))
    }
    /// Number of maps from the generators to a group of the given order, if testing all
    /// relators on each of them, and listing the group, fits in max_work.
    fn assignments(&self, order: usize, letter_work: usize, max_work: usize) -> Result<usize> {
        let exponent = u32::try_from(self.generators)
            .ok()
            .ok_or(Error::TopologyLimit(None))?;
        let assignments = order
            .checked_pow(exponent)
            .ok_or(Error::TopologyLimit(None))?;
        let length: usize = self.relators.iter().map(|r| r.letters().len()).sum();
        let work = length.checked_add(1).and_then(|n| {
            n.checked_mul(assignments.max(order))?
                .checked_mul(letter_work)
        });
        within(work, max_work, "max_work", Error::TopologyLimit)?;
        Ok(assignments)
    }
    /// Count the assignments of group elements, given by index, that satisfy all relators.
    fn count(
        &self,
        order: usize,
        assignments: usize,
        holds: impl Fn(&[usize], &FreeWord) -> bool,
    ) -> usize {
        let mut count = 0;
        let mut choice = vec![0; self.generators];
        for _ in 0..assignments {
            count += usize::from(self.relators.iter().all(|r| holds(&choice, r)));
            for digit in &mut choice {
                *digit += 1;
                if *digit < order {
                    break;
                }
                *digit = 0;
            }
        }
        count
    }
}
fn permutations(degree: usize) -> Vec<Vec<usize>> {
    let mut result = vec![vec![]];
    for value in 0..degree {
        result = result
            .iter()
            .flat_map(|p: &Vec<usize>| {
                (0..=p.len()).map(move |at| {
                    let mut q = p.clone();
                    q.insert(at, value);
                    q
                })
            })
            .collect();
    }
    result
}
