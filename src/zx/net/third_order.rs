// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Third-order reduction of the phase polynomial over all spider variables.
use super::Net;
use crate::{
    RationalPhase as P, Result,
    phase_polynomial::{Budget, Phases, bit, reduce, unit},
};

impl Net {
    /// Spider phases and gadgets multiply the summand by phases of parities of spider
    /// variables, so a sum of parity phases can be replaced by any equal sum. Returns
    /// false and changes nothing if the number of non-Clifford phases stays the same.
    pub(super) fn third_order(&mut self) -> Result<bool> {
        let mut gadgets = vec![];
        let mut variable = self.alive.clone();
        for axel in self.spiders() {
            let zero = self.pauli(axel) && self.phases[axel] == P::ZERO;
            if let Some(leaf) = self.leaf(axel).filter(|_| zero) {
                gadgets.push((axel, leaf));
                variable[axel] = false;
                variable[leaf] = false;
            }
        }
        let spiders: Vec<_> = self.spiders().filter(|&i| variable[i]).collect();
        let mut position = vec![0; self.alive.len()];
        for (k, &i) in spiders.iter().enumerate() {
            position[i] = k;
        }
        let width = spiders.len();
        let mut phases = Phases::new();
        for (k, &i) in spiders.iter().enumerate() {
            if self.phases[i] != P::ZERO {
                phases.insert(unit(width, k), self.phases[i]);
            }
        }
        for &(axel, leaf) in &gadgets {
            let mut parity = vec![0; width.div_ceil(64)];
            for &i in self.near[axel].iter().filter(|&&i| i != leaf) {
                parity[position[i] / 64] |= 1 << (position[i] % 64);
            }
            phases.insert(parity, self.phases[leaf]);
        }
        // The rules that follow need work too.
        let mut budget = Budget(self.work.div_ceil(2));
        let reserved = self.work - budget.0;
        let (reduced, _) = reduce(&phases, width, &mut budget)?;
        self.work = reserved + budget.0;
        let count = |phases: &Phases| phases.values().filter(|p| !super::is_clifford(**p)).count();
        if count(&reduced) >= count(&phases) {
            return Ok(false);
        }
        // A gadget on k spiders is sqrt(2)^(1-k) times its parity phase.
        for (axel, leaf) in gadgets {
            let support = self.near[axel].len() as i128 - 1;
            self.remove(leaf)?;
            self.remove(axel)?;
            self.scale(1 - support, P::ZERO)?;
        }
        for &i in &spiders {
            self.phases[i] = P::ZERO;
        }
        for (parity, phase) in reduced {
            let support: Vec<_> = (0..width).filter(|&k| bit(&parity, k)).collect();
            if let [k] = support[..] {
                self.turn(spiders[k], phase)?;
                continue;
            }
            let leaf = self.add(phase, vec![]);
            let axel = self.add(P::ZERO, vec![]);
            self.toggle(axel, leaf)?;
            for &k in &support {
                self.toggle(axel, spiders[k])?;
            }
            self.scale(support.len() as i128 - 1, P::ZERO)?;
        }
        Ok(true)
    }
}
