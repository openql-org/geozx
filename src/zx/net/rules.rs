// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Exact rules and their queue-driven strategy. Every rule holds for arbitrary
//! values of the tagged phases, which lets callers track where each phase went.
use super::{Net, is_clifford};
use crate::{RationalPhase as P, Result, rewrite::StopReason};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub enum Rule {
    /// Remove an isolated internal Clifford spider, a scalar.
    Isolated,
    /// Remove an internal spider with phase one half or three halves.
    LocalComplement,
    /// Remove an adjacent pair of internal Pauli spiders.
    Pivot,
    /// Remove an internal zero-phase spider of degree two and fuse its neighbors.
    Identity,
    /// Replace a pi axel by a zero axel, negating the leaf.
    AxelSign,
    /// Remove a gadget with at most one support spider.
    Absorb,
    /// Fuse two gadgets with equal support.
    Fusion,
    /// Move an internal non-Clifford phase into a gadget, then pivot.
    PivotGadget,
    /// Separate a neighbor from its boundary, then pivot.
    PivotBoundary,
    /// Replace all parity phases by an equal sum with fewer non-Clifford terms.
    ThirdOrder,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Level {
    /// Internal Clifford spiders only.
    Interior,
    /// Also internal Pauli spiders next to a boundary spider with Pauli phase.
    Clifford,
    /// Also phase gadgets and their fusion.
    Full,
    /// Also third-order identities between the phases of all spiders and gadgets.
    ThirdOrder,
}
impl Net {
    /// Apply rules until none matches or max_steps is reached.
    pub fn simplify(&mut self, level: Level, max_steps: usize) -> Result<StopReason> {
        let mut steps = 0;
        loop {
            let before = steps;
            let all: Vec<_> = self.spiders().collect();
            for i in all {
                self.touch(i);
            }
            // Cheap rules have priority; every change queues the spiders it touches.
            while let Some((stage, i)) =
                (0..3).find_map(|stage| Some((stage, self.pending[stage].pop_first()?)))
            {
                if !self.alive[i] {
                    continue;
                }
                self.charge(1)?;
                if steps == max_steps {
                    // A probe decides whether a further rule would apply.
                    let mut probe = self.clone();
                    if probe.step(stage, i, level)?.is_some() {
                        return Ok(StopReason::StepLimit);
                    }
                } else if let Some(rule) = self.step(stage, i, level)? {
                    *self.rules.entry(rule).or_default() += 1;
                    steps += 1;
                    if self.alive[i] {
                        self.touch(i);
                    }
                }
            }
            // A quiet pass over all spiders proves exhaustion.
            if steps == before {
                let mut next = self.clone();
                if level < Level::ThirdOrder || !next.third_order()? {
                    return Ok(StopReason::NoMatch);
                }
                if steps == max_steps {
                    return Ok(StopReason::StepLimit);
                }
                *self = next;
                *self.rules.entry(Rule::ThirdOrder).or_default() += 1;
                steps += 1;
            }
        }
    }
    fn step(&mut self, stage: usize, i: usize, level: Level) -> Result<Option<Rule>> {
        match stage {
            0 => self.local_rule(i, level),
            1 if level >= Level::Full => self.gadget_pivot(i),
            2 if level > Level::Interior => self.boundary_pivot(i, level),
            _ => Ok(None),
        }
    }
    fn local_rule(&mut self, i: usize, level: Level) -> Result<Option<Rule>> {
        let degree = self.near[i].len();
        if self.internal(i) {
            if degree == 0 && self.phases[i].denominator() == 1 {
                self.remove(i)?;
                if self.phases[i] == P::ZERO {
                    self.scale(2, P::ZERO)?;
                } else {
                    self.scalar = crate::Cyclotomic8::ZERO;
                }
                return Ok(Some(Rule::Isolated));
            }
            if self.phases[i].denominator() == 2 {
                self.local_complement(i)?;
                return Ok(Some(Rule::LocalComplement));
            }
            if self.pauli(i) {
                self.charge(degree)?;
                let partner = self.near[i].iter().copied().find(|&j| self.pauli(j));
                if let Some(j) = partner {
                    self.pivot(i, j)?;
                    return Ok(Some(Rule::Pivot));
                }
            }
            if degree == 2 && self.phases[i] == P::ZERO && self.identity(i)? {
                return Ok(Some(Rule::Identity));
            }
        }
        if level >= Level::Full {
            self.gadget_rule(i)
        } else {
            Ok(None)
        }
    }
    fn local_complement(&mut self, i: usize) -> Result<()> {
        let phase = self.phases[i];
        let near = self.remove(i)?;
        let mut edges = -(near.len() as i128);
        for (k, &a) in near.iter().enumerate() {
            self.turn(a, phase.negated())?;
            for &b in &near[k + 1..] {
                edges += if self.toggle(a, b)? { 1 } else { -1 };
            }
        }
        let eighth = if phase == P::new(1, 2)? { 1 } else { 7 };
        self.scale(edges + 1, P::new(eighth, 4)?)
    }
    /// Remove adjacent unattached Pauli spiders u and v.
    pub(super) fn pivot(&mut self, u: usize, v: usize) -> Result<()> {
        let pi = P::new(1, 1)?;
        let (pu, pv) = (self.phases[u], self.phases[v]);
        let mut a = self.remove(u)?;
        a.retain(|&n| n != v);
        let b = self.remove(v)?;
        // Removed edges: those counted by a and b, and u-v itself.
        let mut edges = -(a.len() as i128 + b.len() as i128 + 1);
        for &i in &a {
            self.turn(i, pv)?;
            for &j in &b {
                if i == j {
                    self.turn(i, pi)?;
                } else {
                    edges += if self.toggle(i, j)? { 1 } else { -1 };
                }
            }
        }
        for &j in &b {
            self.turn(j, pu)?;
        }
        let both = pu == pi && pv == pi;
        self.scale(edges + 2, if both { pi } else { P::ZERO })
    }
    /// Two normalized H edges through a zero spider are one plain edge.
    fn identity(&mut self, i: usize) -> Result<bool> {
        let ends: Vec<_> = self.near[i].iter().copied().collect();
        self.remove(i)?;
        // Keep the larger neighborhood in place.
        let larger = self.near[ends[0]].len() >= self.near[ends[1]].len();
        let (keep, gone) = if larger {
            (ends[0], ends[1])
        } else {
            (ends[1], ends[0])
        };
        self.fuse(keep, gone)?;
        Ok(true)
    }
    /// Merge the variables of two spiders, as a plain edge between them does.
    pub(super) fn fuse(&mut self, keep: usize, gone: usize) -> Result<()> {
        for boundary in self.attached[gone].clone() {
            self.move_end(boundary, keep, self.ends[boundary].hadamard);
        }
        self.collect(keep, gone)?;
        for j in self.remove(gone)? {
            self.connect(keep, j)?;
        }
        Ok(())
    }
    /// Add the phase and tags of `from` to `into`.
    fn collect(&mut self, into: usize, from: usize) -> Result<()> {
        self.turn(into, self.phases[from])?;
        let moved = std::mem::take(&mut self.tags[from]);
        self.tags[into].extend(moved);
        self.close_clifford_group(into);
        Ok(())
    }
    /// A leaf attached to spider i, if i is the axel of a phase gadget.
    pub(super) fn leaf(&self, i: usize) -> Option<usize> {
        let mut near = self.near[i].iter().copied();
        near.find(|&j| self.near[j].len() == 1 && self.internal(j) && !is_clifford(self.phases[j]))
    }
    fn gadget_rule(&mut self, i: usize) -> Result<Option<Rule>> {
        // Accept either member of the axel-leaf pair.
        let single = (self.near[i].len() == 1).then(|| self.near[i].first().copied());
        let axel = match single.flatten() {
            Some(j) if self.pauli(j) && self.leaf(j) == Some(i) => j,
            _ => i,
        };
        if !self.pauli(axel) {
            return Ok(None);
        }
        self.charge(self.near[axel].len())?;
        let Some(leaf) = self.leaf(axel) else {
            return Ok(None);
        };
        if self.phases[axel] != P::ZERO {
            // exp(i pi a (1 xor p)) = exp(i pi a) exp(-i pi a p).
            self.scale(0, self.phases[leaf])?;
            self.phases[leaf] = self.phases[leaf].negated();
            self.phases[axel] = P::ZERO;
            for tag in &mut self.tags[leaf] {
                let sign = if tag.negated { -1 } else { 1 };
                *self.groups.global.entry(tag.source).or_default() += sign;
                tag.negated = !tag.negated;
            }
            return Ok(Some(Rule::AxelSign));
        }
        let support: Vec<_> = self.near[axel]
            .iter()
            .copied()
            .filter(|&j| j != leaf)
            .collect();
        if support.len() <= 1 {
            // sqrt(2)^(1-k) exp(i pi a parity) for a support of size k <= 1.
            self.remove(axel)?;
            self.remove(leaf)?;
            self.scale(1 - support.len() as i128, P::ZERO)?;
            match support.first() {
                Some(&target) => self.collect(target, leaf)?,
                None => {
                    let tags = std::mem::take(&mut self.tags[leaf]);
                    self.groups.unused.extend(tags);
                }
            }
            return Ok(Some(Rule::Absorb));
        }
        let size = support.len() as i128;
        let Some(other) = self.gadgets.insert(support.clone(), axel) else {
            return Ok(None);
        };
        // The table can hold stale entries, which the current structure refutes.
        let same = other != axel
            && self.alive[other]
            && self.pauli(other)
            && self.phases[other] == P::ZERO
            && self.near[other].len() == support.len() + 1
            && support.iter().all(|j| self.near[other].contains(j));
        let Some(other_leaf) = self.leaf(other).filter(|_| same) else {
            return Ok(None);
        };
        self.collect(leaf, other_leaf)?;
        self.remove(other_leaf)?;
        self.remove(other)?;
        self.scale(1 - size, P::ZERO)?;
        if self.phases[leaf] == P::ZERO {
            self.remove(leaf)?;
            self.remove(axel)?;
            self.scale(1 - size, P::ZERO)?;
        }
        Ok(Some(Rule::Fusion))
    }
    /// Replace the phase of v by a gadget with support {v}, which has factor one.
    fn gadgetize(&mut self, v: usize) -> Result<()> {
        let tags = std::mem::take(&mut self.tags[v]);
        let leaf = self.add(self.phases[v], tags);
        let axel = self.add(P::ZERO, vec![]);
        self.phases[v] = P::ZERO;
        self.toggle(axel, leaf)?;
        self.toggle(v, axel)?;
        Ok(())
    }
    fn gadget_pivot(&mut self, i: usize) -> Result<Option<Rule>> {
        if !self.pauli(i) || self.leaf(i).is_some() {
            return Ok(None);
        }
        self.charge(self.near[i].len())?;
        let inside = self.near[i].iter().copied().filter(|&j| self.internal(j));
        let Some(j) = inside.min_by_key(|&j| self.near[j].len()) else {
            return Ok(None);
        };
        self.gadgetize(j)?;
        self.pivot(i, j)?;
        Ok(Some(Rule::PivotGadget))
    }
    fn boundary_pivot(&mut self, i: usize, level: Level) -> Result<Option<Rule>> {
        if !self.pauli(i) || self.leaf(i).is_some() {
            return Ok(None);
        }
        self.charge(self.near[i].len())?;
        let clifford = |j: usize| self.phases[j].denominator() == 1;
        let allowed = |&j: &usize| !self.internal(j) && (level >= Level::Full || clifford(j));
        let candidates = self.near[i].iter().copied().filter(allowed);
        // Pauli phases need no gadget; then prefer small neighborhoods.
        let Some(j) = candidates.min_by_key(|&j| (!clifford(j), self.near[j].len())) else {
            return Ok(None);
        };
        for boundary in self.attached[j].clone() {
            self.space_end(boundary)?;
        }
        if self.phases[j].denominator() > 1 {
            self.gadgetize(j)?;
        }
        self.pivot(i, j)?;
        Ok(Some(Rule::PivotBoundary))
    }
}
