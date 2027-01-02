// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! Finite groups, their actions on finite sets, and action groupoids.
use crate::{
    Error, EvaluationLimits, Result,
    algebra::{rational::Rational, ring::Ring},
    representation::{LinearContext, LinearMap},
};

/// A finite group with the elements 0, 1, ..., given by its checked multiplication table.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FiniteGroup {
    table: Vec<usize>,
    identity: usize,
    inverses: Vec<usize>,
}
impl FiniteGroup {
    /// Check a table whose entry at position g n + h is the product g h, for n elements. The
    /// n^3 cases of associativity are charged to `max_work`. A table that is not that of a
    /// group is an `InvalidGroupAction`.
    pub fn new(order: usize, table: Vec<usize>, limits: EvaluationLimits) -> Result<Self> {
        let size = cube(order, limits)?;
        let invalid = Error::InvalidGroupAction;
        if table.len() != size || table.iter().any(|&g| g >= order) {
            return Err(invalid);
        }
        let product = |g: usize, h: usize| table[g * order + h];
        let neutral = |e: &usize| (0..order).all(|g| product(*e, g) == g && product(g, *e) == g);
        let identity = (0..order).find(neutral).ok_or(invalid.clone())?;
        let inverse = |g| (0..order).find(|&h| product(g, h) == identity);
        let inverses: Option<Vec<_>> = (0..order).map(inverse).collect();
        let inverses = inverses.ok_or(invalid.clone())?;
        let associative = |g, h| {
            let whole = product(g, h);
            (0..order).all(|k| product(whole, k) == product(g, product(h, k)))
        };
        if !(0..order).all(|g| (0..order).all(|h| associative(g, h))) {
            return Err(invalid);
        }
        Ok(Self {
            table,
            identity,
            inverses,
        })
    }
    /// The integers modulo n.
    pub fn cyclic(order: usize, limits: EvaluationLimits) -> Result<Self> {
        let size = cube(order, limits)?;
        let table = (0..size).map(|k| (k / order + k % order) % order);
        Self::new(order, table.collect(), limits)
    }
    /// The number of elements.
    pub fn order(&self) -> usize {
        self.inverses.len()
    }
    /// The neutral element.
    pub fn identity(&self) -> usize {
        self.identity
    }
    /// The product g h. An element that does not exist is an `InvalidGroupAction`.
    pub fn multiply(&self, g: usize, h: usize) -> Result<usize> {
        if g.max(h) >= self.order() {
            return Err(Error::InvalidGroupAction);
        }
        Ok(self.table[g * self.order() + h])
    }
    /// The inverse of g. An element that does not exist is an `InvalidGroupAction`.
    pub fn inverse(&self, g: usize) -> Result<usize> {
        let inverse = self.inverses.get(g).copied();
        inverse.ok_or(Error::InvalidGroupAction)
    }
}
/// n^2, if n^3 is within the work.
fn cube(n: usize, limits: EvaluationLimits) -> Result<usize> {
    let work = n.checked_pow(3).filter(|&work| work <= limits.max_work);
    work.map(|_| n * n).ok_or(Error::EvaluationLimit)
}

/// An action of a finite group G on a finite set X = {0, 1, ...}, and its groupoid X // G: the
/// objects are the points, and there is one arrow x -> g x for every pair of g and x.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FiniteAction {
    group: FiniteGroup,
    points: usize,
    images: Vec<usize>,
}
/// An arrow of an action groupoid: a group element with its source and target.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ActionArrow {
    element: usize,
    source: usize,
    target: usize,
}
impl ActionArrow {
    /// The group element g.
    pub fn element(&self) -> usize {
        self.element
    }
    /// The point x.
    pub fn source(&self) -> usize {
        self.source
    }
    /// The point g x.
    pub fn target(&self) -> usize {
        self.target
    }
}
impl FiniteAction {
    /// Check images whose entry at position g |X| + x is the point g x. The products of all
    /// pairs of elements at all points are charged to `max_work`. Images that violate the laws
    /// 1 x = x and (g h) x = g (h x) are an `InvalidGroupAction`.
    pub fn new(
        group: FiniteGroup,
        points: usize,
        images: Vec<usize>,
        limits: EvaluationLimits,
    ) -> Result<Self> {
        let n = group.order();
        let size = n.checked_mul(points).ok_or(Error::EvaluationLimit)?;
        let work = size.checked_mul(n);
        if work.is_none_or(|work| work > limits.max_work) {
            return Err(Error::EvaluationLimit);
        }
        if images.len() != size || images.iter().any(|&x| x >= points) {
            return Err(Error::InvalidGroupAction);
        }
        let act = |g: usize, x: usize| images[g * points + x];
        let compatible =
            |g, h| (0..points).all(|x| act(group.table[g * n + h], x) == act(g, act(h, x)));
        if !(0..points).all(|x| act(group.identity, x) == x)
            || !(0..n).all(|g| (0..n).all(|h| compatible(g, h)))
        {
            return Err(Error::InvalidGroupAction);
        }
        Ok(Self {
            group,
            points,
            images,
        })
    }
    /// The group.
    pub fn group(&self) -> &FiniteGroup {
        &self.group
    }
    /// The number of points.
    pub fn points(&self) -> usize {
        self.points
    }
    /// The number |G| |X| of arrows.
    pub fn arrow_count(&self) -> usize {
        self.images.len()
    }
    /// The arrow x -> g x. An element or a point that does not exist is an
    /// `InvalidGroupAction`.
    pub fn arrow(&self, element: usize, source: usize) -> Result<ActionArrow> {
        if element >= self.group.order() || source >= self.points {
            return Err(Error::InvalidGroupAction);
        }
        Ok(ActionArrow {
            element,
            source,
            target: self.images[element * self.points + source],
        })
    }
    /// The arrow (h g, x) for `first` = (g, x) and `second` = (h, g x). Arrows that do not
    /// meet are a `BoundaryTypeMismatch`.
    pub fn compose(&self, second: ActionArrow, first: ActionArrow) -> Result<ActionArrow> {
        if second.source != first.target {
            return Err(Error::BoundaryTypeMismatch);
        }
        let element = self.group.multiply(second.element, first.element)?;
        self.arrow(element, first.source)
    }
    /// The arrow in the opposite direction.
    pub fn inverse(&self, arrow: ActionArrow) -> Result<ActionArrow> {
        self.arrow(self.group.inverse(arrow.element)?, arrow.target)
    }
    /// The orbits, which are the isomorphism classes of objects, in the order of their least
    /// points.
    pub fn orbits(&self) -> Vec<Vec<usize>> {
        let mut seen = vec![false; self.points];
        let mut orbits = vec![];
        for start in 0..self.points {
            if seen[start] {
                continue;
            }
            let images = self.images[start..].iter().step_by(self.points);
            let mut orbit: Vec<_> = images.copied().collect();
            orbit.sort_unstable();
            orbit.dedup();
            for &x in &orbit {
                seen[x] = true;
            }
            orbits.push(orbit);
        }
        orbits
    }
    /// The elements that fix a point: the automorphisms of the object. A point that does not
    /// exist is an `InvalidGroupAction`.
    pub fn stabilizer(&self, point: usize) -> Result<Vec<usize>> {
        let arrows = (0..self.group.order()).map(|g| self.arrow(g, point));
        let arrows = arrows.collect::<Result<Vec<_>>>()?;
        let loops = arrows.iter().filter(|arrow| arrow.target == point);
        Ok(loops.map(|arrow| arrow.element).collect())
    }
    /// The groupoid cardinality: the sum of 1 / |Stab(x)| over one point x of each orbit.
    pub fn cardinality(&self) -> Result<Rational> {
        let mut total = Rational::ZERO;
        for orbit in self.orbits() {
            let order = self.stabilizer(orbit[0])?.len();
            total = total.checked_add(Rational::new(1, order as i128)?)?;
        }
        Ok(total)
    }
    /// The action of G x H on X x Y by independent factors. The pair of g and h is the element
    /// g |H| + h, and the pair of x and y is the point x |Y| + y.
    pub fn product(&self, other: &Self, limits: EvaluationLimits) -> Result<Self> {
        let (n, m) = (self.group.order(), other.group.order());
        let order = n.checked_mul(m).ok_or(Error::EvaluationLimit)?;
        let size = cube(order, limits)?;
        let pair = |k: usize| {
            let (g, h) = (k / order, k % order);
            let left = self.group.table[g / m * n + h / m];
            left * m + other.group.table[g % m * m + h % m]
        };
        let group = FiniteGroup::new(order, (0..size).map(pair).collect(), limits)?;
        self.pairs(other, group, limits, |g| (g / m, g % m))
    }
    /// The action of one group on X x Y by the same element on both factors. Different groups
    /// are an `InvalidGroupAction`.
    pub fn diagonal(&self, other: &Self, limits: EvaluationLimits) -> Result<Self> {
        if self.group != other.group {
            return Err(Error::InvalidGroupAction);
        }
        self.pairs(other, self.group.clone(), limits, |g| (g, g))
    }
    fn pairs(
        &self,
        other: &Self,
        group: FiniteGroup,
        limits: EvaluationLimits,
        split: impl Fn(usize) -> (usize, usize),
    ) -> Result<Self> {
        let points = self.points.checked_mul(other.points);
        let points = points.ok_or(Error::EvaluationLimit)?;
        let size = points.checked_mul(group.order());
        let size = size.filter(|&size| size <= limits.max_work);
        let images = (0..size.ok_or(Error::EvaluationLimit)?).map(|k| {
            let ((g, h), pair) = (split(k / points), k % points);
            let (x, y) = (pair / other.points, pair % other.points);
            let (x, y) = (
                self.images[g * self.points + x],
                other.images[h * other.points + y],
            );
            x * other.points + y
        });
        Self::new(group, points, images.collect(), limits)
    }
    /// The matrix on functions on X whose entry at row y and column x is the sum of the
    /// weights of all arrows x -> y, with one weight for each group element. The trace of its
    /// m-th power is the sum over all closed walks of m arrows of the products of weights.
    pub fn transfer<R: Ring + Clone + PartialEq>(
        &self,
        ring: R,
        weights: &[R::Element],
        limits: EvaluationLimits,
    ) -> Result<(LinearMap<R>, LinearContext<R>)> {
        if weights.len() != self.group.order() {
            return Err(Error::ShapeMismatch);
        }
        let n = self.points;
        let context = LinearContext::new(ring.clone(), n, limits)?;
        let mut data = vec![ring.integer(0)?; context.size(2)?];
        for (k, &y) in self.images.iter().enumerate() {
            let entry = &mut data[y * n + k % n];
            *entry = ring.add(entry, &weights[k / n])?;
        }
        Ok((LinearMap::new(1, 1, &data, &context)?, context))
    }
}
impl super::AbelianField {
    /// The regular action of the Galois group on the sheets. Elements are numbered like the
    /// sheets: a unit modulo n acts as the element of the sheet that contains it.
    pub fn galois_action(&self, limits: EvaluationLimits) -> Result<FiniteAction> {
        let n = self.degree();
        let size = cube(n, limits)?;
        let images = (0..size).map(|k| self.act(self.sheets[k / n][0], k % n));
        let images: Vec<_> = images.collect();
        let group = FiniteGroup::new(n, images.clone(), limits)?;
        FiniteAction::new(group, n, images, limits)
    }
}
