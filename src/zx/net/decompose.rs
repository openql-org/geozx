// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Exact values of closed diagrams as sums of simplified terms.
use super::{Level, Net, is_clifford};
use crate::{Cyclotomic8 as C, Error, GlobalFactor, RationalPhase as P, Result};

impl Net {
    /// Close every end with a computational basis state, one bit per end, inputs first.
    pub fn plug(&mut self, bits: &[bool]) -> Result<()> {
        for (&bit, end) in bits.iter().zip(std::mem::take(&mut self.ends)) {
            let phase = if bit { P::new(1, 1)? } else { P::ZERO };
            self.attached[end.spider].clear();
            if end.hadamard {
                // <x|H|b> = (-1)^(bx) / sqrt(2).
                self.turn(end.spider, phase)?;
            } else {
                // sum_s (-1)^(bs) (-1)^(sx) / sqrt(2) = sqrt(2) [x = b].
                let state = self.add(phase, vec![]);
                self.toggle(end.spider, state)?;
            }
            self.scale(-1, P::ZERO)?;
        }
        self.inputs = 0;
        Ok(())
    }
    /// The <0|D|0> entry of a Clifford diagram, without expanding its factor.
    pub fn clifford_corner(mut self) -> Result<(C, GlobalFactor)> {
        self.plug(&vec![false; self.ends.len()])?;
        self.simplify(Level::Full, usize::MAX)?;
        // Local complementation, pivots, and isolated spiders remove every spider.
        Ok((self.scalar, self.factor))
    }
    /// Sum the closed diagram. A Pauli spider next to three to six odd multiples of
    /// pi/4 replaces them by two or three terms; otherwise five of them become one in
    /// three terms, and the last ones are removed in pairs with two terms.
    /// `terms` bounds the simplified diagrams; work is bounded over the whole sum.
    pub fn value(self, terms: &mut usize) -> Result<C> {
        if !self.ends.is_empty() {
            return Err(Error::BoundaryTypeMismatch);
        }
        let mut work = self.work;
        let mut total = C::ZERO;
        let mut stack = vec![self];
        while let Some(mut net) = stack.pop() {
            *terms = terms
                .checked_sub(1)
                .ok_or(Error::EvaluationLimit(Some("max_terms")))?;
            net.work = work;
            net.simplify(Level::Full, usize::MAX)?;
            // Terms can share no result but do share one budget, including copies.
            net.charge(net.phases.len())?;
            work = net.work;
            if net.scalar == C::ZERO {
                continue;
            }
            let mut left: Vec<_> = net.spiders().collect();
            left.retain(|&i| !is_clifford(net.phases[i]));
            left.sort_by_key(|&i| std::cmp::Reverse(net.near[i].len()));
            if let Some((axel, cat)) = net.find_cat()? {
                stack.extend(net.split_cat(axel, &cat)?);
                continue;
            }
            let quarter = |&&i: &&usize| net.phases[i].denominator() == 4;
            let five: Vec<_> = left.iter().filter(quarter).copied().take(5).collect();
            if five.len() == 5 {
                stack.extend(net.magic_cat(five)?);
                continue;
            }
            match left[..] {
                [] => total = total.checked_add(net.factor.apply_to_cyclotomic8(net.scalar)?)?,
                [v] => {
                    // Variable v = 0, then v = 1.
                    let mut one = net.clone();
                    for (term, bit) in [(&mut net, false), (&mut one, true)] {
                        term.fix(v, bit)?;
                    }
                    stack.extend([net, one]);
                }
                [v, w, ..] => {
                    // w = v, then w = 1 - v.
                    let mut opposite = net.clone();
                    net.fuse(v, w)?;
                    opposite.fuse_opposite(v, w)?;
                    stack.extend([net, opposite]);
                }
            }
        }
        Ok(total)
    }
    /// The Pauli spider whose complete neighborhood gives the best term rate.
    fn find_cat(&mut self) -> Result<Option<(usize, Vec<usize>)>> {
        let mut best = None;
        for i in self.spiders() {
            // Increasing base-two logarithm of the term count per spider.
            let order = match self.near[i].len() {
                4 => 0,
                6 => 1,
                5 => 2,
                3 => 3,
                _ => continue,
            };
            let odd = |&j: &usize| self.phases[j].denominator() == 4;
            let better = best.is_none_or(|(other, _)| order < other);
            if better && self.pauli(i) && self.near[i].iter().all(odd) {
                best = Some((order, i));
            }
        }
        self.charge(self.phases.len())?;
        Ok(best.map(|(_, i)| (i, self.near[i].iter().copied().collect())))
    }
    /// Insert a trivial parity gadget on five spiders; its leaf completes a cat.
    fn magic_cat(mut self, mut cat: Vec<usize>) -> Result<Vec<Self>> {
        let axel = self.add(P::ZERO, vec![]);
        let leaf = self.add(P::ZERO, vec![]);
        cat.push(leaf);
        for &j in &cat {
            self.toggle(axel, j)?;
        }
        // A gadget with phase zero on k spiders is sqrt(2)^(1-k).
        self.scale(4, P::ZERO)?;
        self.split_cat(axel, &cat)
    }
    /// The axel restricts its n neighbors x to even parity. With w = exp(i pi/4) and
    /// even |x|, w^|x| is i + (1-i)([x = 0] - i [x = 1...1]) for n = 3, 4, and
    /// (-1+i)/2 + (-1-i)/2 i^|x| + 2 ([x = 0] - i [x = 1...1]) for n = 5, 6, where the
    /// all-ones term is absent for odd n. Phases may differ from pi/4 by a multiple of
    /// pi/2, which stays on the spiders.
    fn split_cat(mut self, axel: usize, cat: &[usize]) -> Result<Vec<Self>> {
        if self.phases[axel] != P::ZERO {
            self.flip(cat[0])?;
        }
        for &j in cat {
            self.turn(j, P::new(-1, 4)?)?;
        }
        let small = cat.len() < 5;
        let mut terms = vec![];
        let mut constant = self.clone();
        let mut corner = self;
        if small {
            constant.multiply(C::new([0, 0, 1, 0], 0))?;
            corner.multiply(C::new([1, 0, -1, 0], 0))?;
        } else {
            let mut square = constant.clone();
            for &j in cat {
                square.turn(j, P::new(1, 2)?)?;
            }
            square.multiply(C::new([-1, 0, -1, 0], 1))?;
            terms.push(square);
            constant.multiply(C::new([-1, 0, 1, 0], 1))?;
            corner.multiply(C::integer(2))?;
        }
        if cat.len() % 2 == 0 {
            for &j in &cat[1..] {
                corner.fuse(cat[0], j)?;
            }
            corner.turn(cat[0], P::new(3, 2)?)?;
        } else {
            for &j in cat {
                corner.fix(j, false)?;
            }
        }
        terms.extend([constant, corner]);
        Ok(terms)
    }
    fn multiply(&mut self, value: C) -> Result<()> {
        self.scalar = self.scalar.checked_mul(value)?;
        Ok(())
    }
    /// Substitute x = 1 - x for the variable of a spider.
    fn flip(&mut self, v: usize) -> Result<()> {
        let phase = self.phases[v];
        self.scale(0, phase)?;
        self.phases[v] = phase.negated();
        self.touch(v);
        for j in self.near[v].clone() {
            self.turn(j, P::new(1, 1)?)?;
        }
        Ok(())
    }
    fn fix(&mut self, v: usize, bit: bool) -> Result<()> {
        let near = self.remove(v)?;
        self.scale(-(near.len() as i128), P::ZERO)?;
        if bit {
            self.scale(0, self.phases[v])?;
            for j in near {
                self.turn(j, P::new(1, 1)?)?;
            }
        }
        Ok(())
    }
    /// Substitute w = 1 - v: exp(i pi b w) = exp(i pi b) exp(-i pi b v).
    fn fuse_opposite(&mut self, v: usize, w: usize) -> Result<()> {
        let phase = self.phases[w];
        self.scale(0, phase)?;
        self.turn(v, phase.negated())?;
        for j in self.remove(w)? {
            if j == v {
                // (-1)^(v (1 - v)) = 1.
                self.scale(-1, P::ZERO)?;
            } else {
                self.turn(j, P::new(1, 1)?)?;
                self.connect(v, j)?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/net.rs"]
mod tests;
