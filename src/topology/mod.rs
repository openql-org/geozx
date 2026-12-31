// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Combinatorial braids, oriented link diagrams, knot groups, and bracket invariants.
//!
//! Crossings are over/under data, which a ZX Graph cannot represent. Interpretation
//! as matrices or gate programs is an explicit functor in `representation`.
mod braid;
mod invariant;
mod khovanov;
mod link;
mod wirtinger;
pub use braid::{Braid, BraidGenerator};
pub use invariant::{jones_polynomial, kauffman_bracket};
pub use khovanov::{KhovanovHomology, khovanov_homology};
pub use link::{LinkCrossing, LinkDiagram};
pub use wirtinger::{artin_group, wirtinger_group};

/// Inclusive budgets for combinatorial topology.
#[derive(Debug, Clone, Copy)]
pub struct TopologyLimits {
    pub max_strands: usize,
    pub max_crossings: usize,
    /// Reduced letters in one free-group word.
    pub max_word: usize,
    /// Crossing-slot visits in a state sum.
    pub max_work: usize,
}
impl Default for TopologyLimits {
    fn default() -> Self {
        Self {
            max_strands: 64,
            max_crossings: 4096,
            max_word: 100_000,
            max_work: 100_000_000,
        }
    }
}
