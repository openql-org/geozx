// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Exact rewriting of ZH diagrams.
use super::{Support, ZhDiagram, ZhKind, ZhNodeId};
use crate::{Error, Result, SiteId, algebra::ring::Ring};
use std::collections::BTreeSet;

/// The parameter of the one-legged box at a spider, and the other boxes with their supports.
type Star<E> = (E, Vec<(ZhNodeId, Support)>);

impl<R: Ring> ZhDiagram<R> {
    /// Undo a change that fails, since arithmetic can overflow after the first edits. Rules
    /// change only the nodes, the scalar, and the next ID.
    fn atomic<T>(&mut self, change: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let old = (self.nodes.clone(), self.scalar.clone(), self.next);
        let result = change(self);
        if result.is_err() {
            (self.nodes, self.scalar, self.next) = old;
        }
        result
    }
    /// Merge the adjacent Z spider b into a. All wires between them disappear.
    pub fn fuse_spiders(&mut self, a: ZhNodeId, b: ZhNodeId) -> Result<()> {
        if a == b || !self.is_z(a) || !self.is_z(b) || !self.node(a)?.legs.contains(&b) {
            return Err(Error::InvalidGraphRewrite);
        }
        while self.node(a)?.legs.contains(&b) {
            self.cut(a, b);
        }
        self.redirect(b, a)
    }
    /// Merge the H-box `inner` into `outer` through the two-legged H-box `joint` between
    /// them. `inner` and `joint` have parameter -1, and the scalar gains a factor 2.
    /// With a two-legged `inner` this cancels two Hadamards.
    pub fn fuse_boxes(&mut self, inner: ZhNodeId, joint: ZhNodeId, outer: ZhNodeId) -> Result<()> {
        let minus = self.ring.integer(-1)?;
        let legs = &self.node(joint)?.legs;
        let between = *legs == [inner, outer] || *legs == [outer, inner];
        let signs = *self.parameter(inner)? == minus && *self.parameter(joint)? == minus;
        self.parameter(outer)?;
        if !between || !signs || BTreeSet::from([inner, joint, outer]).len() != 3 {
            return Err(Error::InvalidGraphRewrite);
        }
        self.multiply_scalar(&self.ring.integer(2)?)?;
        self.detach(joint);
        self.redirect(inner, outer)
    }
    /// Bring the diagram into the form used by the variable rules: Z spiders are joined
    /// only to H-boxes and boundaries, and distinct H-boxes have distinct nonempty sets
    /// of Z spiders and parameters other than 1. Surviving Z spiders keep their IDs.
    pub fn normalize(&mut self) -> Result<()> {
        self.atomic(Self::normalize_in_place)
    }
    fn normalize_in_place(&mut self) -> Result<()> {
        self.validate()?;
        // A Z spider with two legs is a wire, so one can stand on every other wire.
        let ids: Vec<_> = self.nodes.keys().copied().collect();
        for &id in &ids {
            if self.is_z(id) {
                continue;
            }
            let legs = self.node(id)?.legs.clone();
            let loops = legs.iter().filter(|&&x| x == id).count() / 2;
            let others = legs.iter().filter(|&&x| x > id && !self.is_z(x));
            let wires: Vec<_> = others.chain(std::iter::repeat_n(&id, loops)).collect();
            for &other in wires {
                self.cut(id, other);
                let z = self.add_node(ZhKind::Z, self.node(id)?.site)?;
                self.connect(id, z)?;
                self.connect(z, other)?;
            }
        }
        for &id in &ids {
            while self.is_z(id) {
                let near = &self.node(id)?.legs;
                let Some(other) = near.iter().copied().find(|&x| self.is_z(x)) else {
                    break;
                };
                if other == id {
                    self.cut(id, id);
                } else {
                    self.fuse_spiders(id, other)?;
                }
            }
        }
        for id in ids {
            let Some(ZhKind::H(a)) = self.nodes.get(&id).map(|n| n.kind.clone()) else {
                continue;
            };
            let site = self.node(id)?.site;
            let support = self.detach(id).into_iter().collect();
            self.multiply_box(support, &a, site)?;
        }
        Ok(())
    }
    /// The H-box on exactly this set of Z spiders, in normal form.
    fn find_box(&self, support: &Support) -> Option<ZhNodeId> {
        let spiders = support.iter().filter_map(|z| self.nodes.get(z));
        let legs = &spiders.min_by_key(|n| n.legs.len())?.legs;
        legs.iter().copied().find(|x| {
            let node = &self.nodes[x];
            let is_box = matches!(node.kind, ZhKind::H(_));
            is_box
                && node.legs.len() == support.len()
                && node.legs.iter().all(|z| support.contains(z))
        })
    }
    /// Multiply by a^(product of the variables), keeping the normal form.
    fn multiply_box(&mut self, support: Support, a: &R::Element, site: SiteId) -> Result<()> {
        if support.is_empty() {
            return self.multiply_scalar(a);
        }
        let mut site = site;
        let mut a = a.clone();
        if let Some(old) = self.find_box(&support) {
            a = self.ring.mul(&a, self.parameter(old)?)?;
            site = self.node(old)?.site;
            self.detach(old);
        }
        if a != self.ring.integer(1)? {
            let id = self.add_node(ZhKind::H(a), site)?;
            for z in support {
                self.connect(id, z)?;
            }
        }
        Ok(())
    }
    /// Smallest m with a^(2^m) = 1, if a power computation finds one.
    fn two_power_order(&self, a: &R::Element) -> Result<Option<usize>> {
        let one = self.ring.integer(1)?;
        let mut power = a.clone();
        for m in 0..32 {
            if power == one {
                return Ok(Some(m));
            }
            // Elements of infinite order eventually overflow.
            let Ok(square) = self.ring.mul(&power, &power) else {
                break;
            };
            power = square;
        }
        Ok(None)
    }
    /// Largest degree in the expansion of a^(m1 xor ... xor mk), or None if it needs an
    /// inverse of a that is not a power of a.
    fn degree(&self, a: &R::Element, k: usize) -> Result<Option<usize>> {
        if k < 2 {
            return Ok(Some(k));
        }
        Ok(self.two_power_order(a)?.map(|m| m.min(k)))
    }
    /// Multiply by a^(W (m1 xor ... xor mk)), where W and the m are products of variables:
    /// m1 xor ... xor mk is the sum over nonempty T of (-2)^(|T|-1) times its product.
    fn multiply_parity(
        &mut self,
        w: &Support,
        parity: &[Support],
        a: &R::Element,
        site: SiteId,
    ) -> Result<()> {
        let degree = self.degree(a, parity.len())?;
        let degree = degree.ok_or(Error::InvalidGraphRewrite)?;
        // Products of t monomials, with the index after the last chosen one.
        let mut terms = vec![(w.clone(), 0)];
        let mut power = a.clone();
        for t in 1..=degree {
            if t > 1 {
                // The previous power has an order 2^m with m > 1; its inverse square is
                // its power with exponent 2^m - 2.
                let order = self.two_power_order(&power)?.unwrap_or(1);
                power = self.ring.power(&power, (1u64 << order) - 2)?;
            }
            let mut longer = vec![];
            for (union, start) in terms {
                for (k, monomial) in parity.iter().enumerate().skip(start) {
                    longer.push((&union | monomial, k + 1));
                }
            }
            terms = longer;
            for (support, _) in &terms {
                self.multiply_box(support.clone(), &power, site)?;
            }
        }
        Ok(())
    }
    /// Boxes added by `multiply_parity`, or None if it does not apply.
    fn growth(&self, a: &R::Element, k: usize) -> Result<Option<usize>> {
        let Some(degree) = self.degree(a, k)? else {
            return Ok(None);
        };
        let mut total = 0usize;
        let mut binomial = 1usize;
        for t in 1..=degree {
            // Consecutive binomials: the division is exact.
            binomial = binomial.saturating_mul(k + 1 - t) / t;
            total = total.saturating_add(binomial);
        }
        Ok(Some(total))
    }
    /// The boxes of a Z spider without boundary legs: parameter of the one-legged box,
    /// if any, and the other supports without the spider, if all have parameter -1.
    fn star(&self, y: ZhNodeId) -> Result<Option<Star<R::Element>>> {
        let minus = self.ring.integer(-1)?;
        let mut own = self.ring.integer(1)?;
        let mut others = vec![];
        for &id in &self.node(y)?.legs {
            let node = self.node(id)?;
            let ZhKind::H(a) = &node.kind else {
                return Ok(None);
            };
            let rest: Support = node.legs.iter().copied().filter(|&z| z != y).collect();
            if rest.len() + 1 != node.legs.len() {
                return Ok(None);
            }
            if rest.is_empty() {
                own = self.ring.mul(&own, a)?;
            } else if *a == minus {
                others.push((id, rest));
            } else {
                return Ok(None);
            }
        }
        let normal = others.iter().flat_map(|(_, s)| s).all(|&z| self.is_z(z));
        Ok((normal && self.is_z(y)).then_some((own, others)))
    }
    /// Sum over a Z spider whose only box, if any, has one leg: a factor 1 + a, or 2.
    pub fn sum_isolated(&mut self, y: ZhNodeId) -> Result<()> {
        match self.star(y)? {
            Some((a, others)) if others.is_empty() => {
                self.multiply_scalar(&self.ring.add(&self.ring.integer(1)?, &a)?)?;
                for id in self.detach(y) {
                    self.detach(id);
                }
                Ok(())
            }
            _ => Err(Error::InvalidGraphRewrite),
        }
    }
    /// Data of a hyperpivot: the monomials whose parity z takes.
    fn pivot(&self, y: ZhNodeId, z: ZhNodeId) -> Result<Option<Vec<Support>>> {
        let Some((own, others)) = self.star(y)? else {
            return Ok(None);
        };
        let alone = Support::from([z]);
        let count = others.len();
        let mut parity: Vec<_> = others.into_iter().map(|(_, s)| s).collect();
        parity.retain(|s| *s != alone);
        // Exactly one box joins y to z alone, and z occurs in no other monomial.
        if parity.len() + 1 != count || parity.iter().any(|s| s.contains(&z)) {
            return Ok(None);
        }
        if own == self.ring.integer(-1)? {
            parity.push(Support::new());
        } else if own != self.ring.integer(1)? {
            return Ok(None);
        }
        // An open wire can only be identified with another single wire.
        let single = parity.len() == 1 && parity[0].len() == 1;
        for id in &self.node(z)?.legs {
            let node = self.node(*id)?;
            let allowed = match node.kind {
                ZhKind::Boundary => single,
                ZhKind::Z => false,
                ZhKind::H(_) => node.legs.iter().all(|&x| self.is_z(x)),
            };
            if !allowed {
                return Ok(None);
            }
        }
        Ok(Some(parity))
    }
    /// Sum over y, whose boxes all have parameter -1, and over z, which occurs in one of
    /// them only together with y. The sum over y is 2 if z equals the parity of the other
    /// monomials of y and 0 otherwise, so z is replaced by that parity. Parameters a in
    /// boxes on z must satisfy a^(2^m) = 1 unless the parity has at most one monomial.
    pub fn hyperpivot(&mut self, y: ZhNodeId, z: ZhNodeId) -> Result<()> {
        self.atomic(|d| d.hyperpivot_in_place(y, z))
    }
    fn hyperpivot_in_place(&mut self, y: ZhNodeId, z: ZhNodeId) -> Result<()> {
        let parity = self.pivot(y, z)?.ok_or(Error::InvalidGraphRewrite)?;
        if self.pivot_growth(y, z, parity.len())?.is_none() {
            return Err(Error::InvalidGraphRewrite);
        }
        self.multiply_scalar(&self.ring.integer(2)?)?;
        for id in self.detach(y) {
            self.detach(id);
        }
        for id in self.node(z)?.legs.clone() {
            let node = self.node(id)?.clone();
            if let ZhKind::H(a) = &node.kind {
                self.detach(id);
                let mut w: Support = node.legs.into_iter().collect();
                w.remove(&z);
                self.multiply_parity(&w, &parity, a, node.site)?;
            } else {
                // `pivot` allows a boundary only for one single-variable monomial.
                self.cut(id, z);
                for &to in parity.iter().flatten() {
                    self.connect(id, to)?;
                }
            }
        }
        self.detach(z);
        Ok(())
    }
    /// Boxes added minus boxes removed, or None if a parameter prevents the pivot.
    fn pivot_growth(&self, y: ZhNodeId, z: ZhNodeId, k: usize) -> Result<Option<i128>> {
        let mut total = -(self.node(y)?.legs.len() as i128);
        for &id in &self.node(z)?.legs {
            if let ZhKind::H(a) = &self.node(id)?.kind
                && !self.node(id)?.legs.contains(&y)
            {
                let Some(added) = self.growth(a, k)? else {
                    return Ok(None);
                };
                total += added as i128 - 1;
            }
        }
        Ok(Some(total))
    }
    /// Data of a local complementation: the square root of -1 and the monomials.
    fn complement(&self, y: ZhNodeId) -> Result<Option<(R::Element, Vec<Support>)>> {
        let Some((a, others)) = self.star(y)? else {
            return Ok(None);
        };
        let square = self.ring.mul(&a, &a)?;
        let supports = others.into_iter().map(|(_, s)| s).collect();
        Ok((square == self.ring.integer(-1)?).then_some((a, supports)))
    }
    /// Sum over y, whose one-legged box has a parameter a with a^2 = -1 and whose other
    /// boxes have parameter -1: (1 + a) (-a)^(parity of the other monomials).
    pub fn local_complement(&mut self, y: ZhNodeId) -> Result<()> {
        self.atomic(|d| d.local_complement_in_place(y))
    }
    fn local_complement_in_place(&mut self, y: ZhNodeId) -> Result<()> {
        let found = self.complement(y)?;
        let (a, parity) = found.ok_or(Error::InvalidGraphRewrite)?;
        let site = self.node(y)?.site;
        let minus = self.ring.mul(&self.ring.integer(-1)?, &a)?;
        self.multiply_scalar(&self.ring.add(&self.ring.integer(1)?, &a)?)?;
        for id in self.detach(y) {
            self.detach(id);
        }
        self.multiply_parity(&Support::new(), &parity, &minus, site)
    }
    /// The best rule that removes y, with the number of boxes it can add.
    fn best_rule(&self, y: ZhNodeId, work: &mut Option<usize>) -> Result<Option<(i128, Step)>> {
        let mut best: Option<(i128, Step)> = None;
        let mut visited = 1;
        if let Some((_, others)) = self.star(y)? {
            let legs = self.node(y)?.legs.len() as i128;
            if others.is_empty() {
                best = Some((-legs, Step::Sum));
            } else if let Some((a, parity)) = self.complement(y)? {
                visited += parity.len();
                let negative = self.ring.mul(&self.ring.integer(-1)?, &a)?;
                let growth = self.growth(&negative, parity.len())?;
                best = growth.map(|g| (g as i128 - legs, Step::Complement));
            } else {
                for z in others
                    .iter()
                    .filter(|(_, s)| s.len() == 1)
                    .flat_map(|(_, s)| s)
                {
                    visited += others.len() + self.node(*z)?.legs.len();
                    if let Some(parity) = self.pivot(y, *z)?
                        && let Some(growth) = self.pivot_growth(y, *z, parity.len())?
                        && best.is_none_or(|(old, _)| growth < old)
                    {
                        best = Some((growth, Step::Pivot(*z)));
                    }
                }
            }
        }
        *work = work.and_then(|w| w.checked_sub(visited));
        Ok(best)
    }
    /// Normalize, then remove Z spiders without boundary legs while a rule applies. The
    /// value is unchanged. An exhausted `max_work` returns the valid diagram found so far
    /// with `complete` set to false; a remaining spider is not a proof of minimality. An
    /// error undoes all steps.
    pub fn simplify(&mut self, options: ZhOptions) -> Result<ZhReport> {
        self.atomic(|d| d.simplify_in_place(options))
    }
    fn simplify_in_place(&mut self, options: ZhOptions) -> Result<ZhReport> {
        self.normalize_in_place()?;
        let mut report = ZhReport {
            sums: 0,
            hyperpivots: 0,
            complements: 0,
            complete: true,
        };
        let mut work = Some(options.max_work);
        let mut queue: Support = self.nodes.keys().copied().collect();
        // Rules that add no boxes come first; others wait until the queue is empty.
        let mut growing = false;
        loop {
            let Some(y) = queue.pop_first() else {
                if growing {
                    return Ok(report);
                }
                growing = true;
                queue = self.nodes.keys().copied().collect();
                continue;
            };
            if !self.is_z(y) {
                continue;
            }
            let rule = self.best_rule(y, &mut work)?;
            let limit = if growing {
                options.max_growth as i128
            } else {
                0
            };
            let rule = rule.filter(|(growth, _)| *growth <= limit);
            let mut touched = Support::new();
            if let Some((growth, step)) = rule {
                touched = self.around(y);
                if let Step::Pivot(z) = step {
                    touched.extend(self.around(z));
                }
                let cost = touched.len() + growth.max(0) as usize;
                work = work.and_then(|w| w.checked_sub(cost));
            }
            if work.is_none() {
                report.complete = false;
                return Ok(report);
            }
            let Some((_, step)) = rule else {
                continue;
            };
            match step {
                Step::Sum => {
                    self.sum_isolated(y)?;
                    report.sums += 1;
                }
                Step::Complement => {
                    self.local_complement_in_place(y)?;
                    report.complements += 1;
                }
                Step::Pivot(z) => {
                    self.hyperpivot_in_place(y, z)?;
                    report.hyperpivots += 1;
                }
            }
            queue.extend(touched);
            growing = false;
        }
    }
    /// Z spiders that share a box with this one.
    fn around(&self, y: ZhNodeId) -> Support {
        let boxes = self.nodes[&y].legs.iter();
        boxes
            .flat_map(|id| self.nodes[id].legs.iter().copied())
            .collect()
    }
}
#[derive(Clone, Copy)]
enum Step {
    Sum,
    Complement,
    Pivot(ZhNodeId),
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ZhOptions {
    /// Most H-boxes that one rule may add.
    pub max_growth: usize,
    /// Visited boxes and spiders.
    pub max_work: usize,
}
impl Default for ZhOptions {
    fn default() -> Self {
        Self {
            max_growth: 16,
            max_work: 1 << 24,
        }
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ZhReport {
    pub sums: usize,
    pub hyperpivots: usize,
    pub complements: usize,
    /// False if `max_work` ended the search.
    pub complete: bool,
}
