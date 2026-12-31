// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Braid words as arrows of the free braided category on one object.
use super::TopologyLimits;
use crate::{
    Error, Result,
    algebra::free_group::FreeWord,
    category::{Dagger, Monoidal, Morphism},
};

/// A crossing of the strands at `position` and `position + 1`.
/// In a positive crossing the left strand passes over the right one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BraidGenerator {
    pub position: usize,
    pub positive: bool,
}
/// Generators are listed in application order. PartialEq compares words;
/// use `is_equivalent` for equality in the braid group.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Braid {
    strands: usize,
    word: Vec<BraidGenerator>,
}
impl Braid {
    /// Conventional signed notation: i means sigma_i and -i its inverse, from 1.
    pub fn new(strands: usize, word: &[i64], limits: &TopologyLimits) -> Result<Self> {
        let mut generators = Vec::with_capacity(word.len().min(limits.max_crossings));
        for &index in word {
            let number = usize::try_from(index.unsigned_abs()).map_err(|_| Error::InvalidBraid)?;
            if number == 0 || number >= strands {
                return Err(Error::InvalidBraid);
            }
            generators.push(BraidGenerator {
                position: number - 1,
                positive: index > 0,
            });
        }
        Self::checked(strands, generators, limits)
    }
    fn checked(strands: usize, word: Vec<BraidGenerator>, limits: &TopologyLimits) -> Result<Self> {
        if strands > limits.max_strands || word.len() > limits.max_crossings {
            return Err(Error::TopologyLimit);
        }
        Ok(Self { strands, word })
    }
    /// The braiding: `left` strands pass together over `right` strands.
    pub fn braiding(left: usize, right: usize, limits: &TopologyLimits) -> Result<Self> {
        let strands = left.checked_add(right).ok_or(Error::TopologyLimit)?;
        let crossings = left.checked_mul(right).ok_or(Error::TopologyLimit)?;
        if strands > limits.max_strands || crossings > limits.max_crossings {
            return Err(Error::TopologyLimit);
        }
        let word = (0..left)
            .rev()
            .flat_map(|strand| strand..strand + right)
            .map(|position| BraidGenerator {
                position,
                positive: true,
            })
            .collect();
        Ok(Self { strands, word })
    }
    pub fn strands(&self) -> usize {
        self.strands
    }
    pub fn word(&self) -> &[BraidGenerator] {
        &self.word
    }
    /// Labels of the top strands as words in the bottom strand labels. This is
    /// Artin's faithful action on the free group; words can grow exponentially.
    pub fn artin_action(&self, limits: &TopologyLimits) -> Result<Vec<FreeWord>> {
        let mut labels: Vec<_> = (0..self.strands).map(FreeWord::generator).collect();
        for g in &self.word {
            let i = g.position;
            let (left, right) = (labels[i].clone(), labels[i + 1].clone());
            // The over strand keeps its label and conjugates the other one.
            (labels[i], labels[i + 1]) = if g.positive {
                (left.conjugate(&right, limits.max_word)?, left)
            } else {
                let under = right.inverse().conjugate(&left, limits.max_word)?;
                (right, under)
            };
        }
        Ok(labels)
    }
    /// Decide equality in the braid group (isotopy with fixed ends).
    pub fn is_equivalent(&self, rhs: &Self, limits: &TopologyLimits) -> Result<bool> {
        Ok(
            self.strands == rhs.strands
                && self.artin_action(limits)? == rhs.artin_action(limits)?,
        )
    }
}
impl Morphism for Braid {
    type Object = usize;
    type Context = TopologyLimits;
    fn source(&self) -> usize {
        self.strands
    }
    fn target(&self) -> usize {
        self.strands
    }
    fn identity(strands: &usize, limits: &TopologyLimits) -> Result<Self> {
        Self::checked(*strands, vec![], limits)
    }
    fn after(&self, first: &Self, limits: &TopologyLimits) -> Result<Self> {
        if self.strands != first.strands {
            return Err(Error::BoundaryTypeMismatch);
        }
        let word = first.word.iter().chain(&self.word).copied().collect();
        Self::checked(self.strands, word, limits)
    }
}
impl Monoidal for Braid {
    fn beside(&self, right: &Self, limits: &TopologyLimits) -> Result<Self> {
        let strands = self
            .strands
            .checked_add(right.strands)
            .ok_or(Error::TopologyLimit)?;
        let shifted = right.word.iter().map(|g| BraidGenerator {
            position: g.position + self.strands,
            ..*g
        });
        let word = self.word.iter().copied().chain(shifted).collect();
        Self::checked(strands, word, limits)
    }
}
/// The dagger is the inverse braid.
impl Dagger for Braid {
    fn dagger(&self, limits: &TopologyLimits) -> Result<Self> {
        let inverse = self.word.iter().rev().map(|g| BraidGenerator {
            positive: !g.positive,
            ..*g
        });
        Self::checked(self.strands, inverse.collect(), limits)
    }
}
