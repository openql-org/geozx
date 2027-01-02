// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Reduced words in finitely generated free groups.
use crate::{Error, Result};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Letter {
    pub generator: usize,
    pub inverse: bool,
}
/// A freely reduced word. Structural equality is equality in the free group.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Default)]
pub struct FreeWord {
    letters: Vec<Letter>,
}
impl FreeWord {
    pub fn generator(generator: usize) -> Self {
        Self {
            letters: vec![Letter {
                generator,
                inverse: false,
            }],
        }
    }
    /// Reduce a letter sequence.
    pub fn new(letters: impl IntoIterator<Item = Letter>) -> Self {
        let mut word = Self::default();
        for letter in letters {
            word.push(letter);
        }
        word
    }
    fn push(&mut self, letter: Letter) {
        let cancels = self
            .letters
            .last()
            .is_some_and(|l| l.generator == letter.generator && l.inverse != letter.inverse);
        if cancels {
            self.letters.pop();
        } else {
            self.letters.push(letter);
        }
    }
    pub fn letters(&self) -> &[Letter] {
        &self.letters
    }
    pub fn is_identity(&self) -> bool {
        self.letters.is_empty()
    }
    pub fn inverse(&self) -> Self {
        let letters = self.letters.iter().rev();
        Self {
            letters: letters
                .map(|l| Letter {
                    generator: l.generator,
                    inverse: !l.inverse,
                })
                .collect(),
        }
    }
    /// Reduced product; TopologyLimit if it is longer than max_word.
    pub fn checked_mul(&self, rhs: &Self, max_word: usize) -> Result<Self> {
        let mut word = self.clone();
        for &letter in &rhs.letters {
            word.push(letter);
        }
        if word.letters.len() > max_word {
            return Err(Error::TopologyLimit(Some("max_word")));
        }
        Ok(word)
    }
    /// The conjugate self * word * self^-1.
    pub fn conjugate(&self, word: &Self, max_word: usize) -> Result<Self> {
        // Intermediate products exceed the reduced result by at most |self|.
        let slack = max_word.saturating_add(self.letters.len());
        self.checked_mul(word, slack)?
            .checked_mul(&self.inverse(), max_word)
    }
}
