// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Products of placed shared labels, and cut ranks that survive two kinds of error.
//!
//! A tensor close to a product Y is written Y = Z + G + E. The divisible error G is small
//! at the prime two, and E is small in the real norm. Neither error alone, nor both, can
//! remove more than a computable part of the cut ranks of Y from Z.
use crate::{
    Cyclotomic8 as C, Error, EuclideanSpace, EvaluationLimits, Result, SiteId,
    algebra::ring::Ring,
    spectrum::PlacedState,
    tensor_network::{Tensor, volume},
};
use std::collections::BTreeSet;

/// The tensor sum_j e_j (x) ... (x) e_j with one axis at each listed site. Two sites give
/// a wire, and more give a copied index.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SharedLabel {
    pub dimension: usize,
    pub sites: Vec<SiteId>,
}
/// Tensor product of independent shared labels. Axes follow the labels in order, and the
/// sites of each label in order.
#[derive(Debug, Clone, PartialEq)]
pub struct LabelProduct {
    space: EuclideanSpace,
    labels: Vec<SharedLabel>,
}
/// Sizes of the errors in Y = Z + G + E for a label product Y.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct TwoErrorBound {
    /// Least b with 2^b Z integral.
    pub denominator_bits: u32,
    /// Greatest q >= 0 with G divisible by 2^q; zero also if G is not integral, and None
    /// if G vanishes.
    pub divisibility_bits: Option<u32>,
    /// The ratio |E|^2 / |Y|^2 of squared Frobenius norms, rounded to f64 from an exact
    /// fraction.
    pub error_ratio_squared: f64,
}
impl TwoErrorBound {
    /// A factor k with rank(Z) >= k rank(Y) across every cut, evaluated in f64. With
    /// x = |E|/|Y| it is (1 - x^2) (q - log2(1 + x / sqrt(1 - x^2))) / (q + b), or zero
    /// if that is negative or x >= 1.
    pub fn retained_rank_ratio(&self) -> f64 {
        let kept = 1. - self.error_ratio_squared;
        if kept <= 0. {
            return 0.;
        }
        let Some(q) = self.divisibility_bits else {
            return kept;
        };
        let loss = (1. + (self.error_ratio_squared / kept).sqrt()).log2();
        let arithmetic = (f64::from(q) - loss) / (f64::from(q) + f64::from(self.denominator_bits));
        // Also covers 0/0 when q = b = 0.
        (kept * arithmetic).max(0.)
    }
}
impl LabelProduct {
    /// Every label needs a positive dimension and at least one registered site.
    pub fn new(space: EuclideanSpace, labels: Vec<SharedLabel>) -> Result<Self> {
        space.validate()?;
        for label in &labels {
            if label.dimension == 0 || label.sites.is_empty() {
                return Err(Error::ShapeMismatch);
            }
            for &site in &label.sites {
                space.site(site)?;
            }
        }
        Ok(Self { space, labels })
    }
    pub fn space(&self) -> &EuclideanSpace {
        &self.space
    }
    pub fn labels(&self) -> &[SharedLabel] {
        &self.labels
    }
    /// Site of each axis.
    pub fn axis_sites(&self) -> Vec<SiteId> {
        let sites = self.labels.iter().flat_map(|l| &l.sites);
        sites.copied().collect()
    }
    fn dimensions(&self) -> Vec<usize> {
        let axes = self.labels.iter();
        axes.flat_map(|l| l.sites.iter().map(|_| l.dimension))
            .collect()
    }
    /// The zero-one components over a ring.
    pub fn tensor<R: Ring>(
        &self,
        ring: &R,
        limits: EvaluationLimits,
    ) -> Result<Tensor<R::Element>> {
        let dimensions = self.dimensions();
        let size = volume(dimensions.iter().copied())?;
        if size > limits.max_entries {
            return Err(Error::EvaluationLimit(Some("max_entries")));
        }
        let mut support = vec![0];
        for label in &self.labels {
            // Offset of e_1 (x) ... (x) e_1 inside this label's axes.
            let step = label.sites.iter().fold(0, |s, _| s * label.dimension + 1);
            let block = volume(label.sites.iter().map(|_| label.dimension))?;
            support = support
                .iter()
                .flat_map(|at| (0..label.dimension).map(move |j| at * block + j * step))
                .collect();
        }
        let mut data = vec![ring.integer(0)?; size];
        for at in support {
            data[at] = ring.integer(1)?;
        }
        Tensor::new(dimensions, data)
    }
    /// Exact flattening rank: the product of the dimensions of all labels with axes on
    /// both sides. It is the same over every field.
    pub fn cut_rank(&self, side: &[bool]) -> Result<usize> {
        let mut rest = side;
        let mut rank = 1usize;
        for label in &self.labels {
            let (axes, tail) = rest
                .split_at_checked(label.sites.len())
                .ok_or(Error::InvalidCut)?;
            rest = tail;
            if axes.contains(&true) && axes.contains(&false) {
                rank = rank
                    .checked_mul(label.dimension)
                    .ok_or(Error::EvaluationLimit(None))?;
            }
        }
        if !rest.is_empty() {
            return Err(Error::InvalidCut);
        }
        Ok(rank)
    }
    /// Half the perimeter of the convex hull: the distance for two sites, and zero if all
    /// sites coincide. In dimension three and above only two distinct sites are supported.
    fn half_perimeter(&self, sites: &BTreeSet<SiteId>) -> Result<f64> {
        let ids: Vec<_> = sites.iter().copied().collect();
        if self.space.dimension() != 2 || ids.len() < 3 {
            if self.space.dimension() > 2 && ids.len() > 2 {
                return Err(Error::DimensionMismatch {
                    expected: 2,
                    actual: self.space.dimension(),
                });
            }
            let mut longest = 0f64;
            for (k, &a) in ids.iter().enumerate() {
                for &b in &ids[k + 1..] {
                    longest = longest.max(self.space.distance(a, b)?);
                }
            }
            return Ok(longest);
        }
        let origin = self.space.site(ids[0])?.coordinates();
        let mut points = vec![];
        let mut scale = 0f64;
        for &id in &ids {
            let p = self.space.site(id)?.coordinates();
            let q = [p[0] - origin[0], p[1] - origin[1]];
            scale = scale.max(q[0].abs()).max(q[1].abs());
            points.push(q);
        }
        if scale == 0. {
            return Ok(0.);
        }
        // Scaled coordinates keep the orientation tests in range.
        let mut points: Vec<_> = points.iter().map(|p| p.map(|x| x / scale)).collect();
        points.sort_by(|a, b| a[0].total_cmp(&b[0]).then(a[1].total_cmp(&b[1])));
        let lower = chain_length(points.iter().copied());
        let upper = chain_length(points.iter().rev().copied());
        let result = (lower + upper) / 2. * scale;
        if !result.is_finite() {
            return Err(Error::GeometryOverflow);
        }
        Ok(result)
    }
    /// The weighted length w(Y): the sum over labels of half the perimeter of the hull of
    /// their sites times log2(dimension), in f64. In dimensions one and two it equals the
    /// cut-rank functional of Y. For wires it is the transport cost.
    pub fn weighted_length(&self) -> Result<f64> {
        let mut total = 0.;
        for label in &self.labels {
            let sites = label.sites.iter().copied().collect();
            total += self.half_perimeter(&sites)? * (label.dimension as f64).log2();
        }
        if !total.is_finite() {
            return Err(Error::GeometryOverflow);
        }
        Ok(total)
    }
    /// Place a tensor with the axes of this product at the same sites.
    pub fn place<R: Ring>(
        &self,
        ring: &R,
        tensor: &Tensor<R::Element>,
        limits: EvaluationLimits,
    ) -> Result<PlacedState> {
        if tensor.dimensions() != self.dimensions() {
            return Err(Error::ShapeMismatch);
        }
        let space = self.space.clone();
        PlacedState::from_tensor(ring, tensor, space, self.axis_sites(), limits)
    }
    /// Measure the errors of Y = Z + G + E, where `main` is Z, `divisible` is G, and E is
    /// the exact remainder. All components must be rational, hence dyadic.
    pub fn two_error_bound(
        &self,
        main: &Tensor<C>,
        divisible: &Tensor<C>,
        limits: EvaluationLimits,
    ) -> Result<TwoErrorBound> {
        let dimensions = self.dimensions();
        if main.dimensions() != dimensions || divisible.dimensions() != dimensions {
            return Err(Error::ShapeMismatch);
        }
        let exact = self.tensor(&crate::algebra::ring::CyclotomicRing, limits)?;
        let mut denominator_bits = 0;
        let mut divisibility_bits = None;
        let mut errors = C::ZERO;
        let mut support = 0usize;
        for ((&y, &z), &g) in exact.data().iter().zip(main.data()).zip(divisible.data()) {
            if [z, g].iter().any(|x| x.coefficients()[1..] != [0; 3]) {
                return Err(Error::UnsupportedCoefficient);
            }
            denominator_bits = denominator_bits.max(z.exponent());
            if g != C::ZERO {
                // Canonical fractions have odd numerators, so these have valuation <= 0.
                let bits = g.coefficients()[0].trailing_zeros();
                divisibility_bits = Some(divisibility_bits.map_or(bits, |q: u32| q.min(bits)));
            }
            let e = y.checked_sub(z)?.checked_sub(g)?;
            errors = errors.checked_add(e.checked_mul(e)?)?;
            support += usize::from(y == C::ONE);
        }
        let squared = errors.coefficients()[0] as f64 * 2f64.powf(-f64::from(errors.exponent()));
        Ok(TwoErrorBound {
            denominator_bits,
            divisibility_bits,
            error_ratio_squared: squared / support as f64,
        })
    }
    /// A lower bound for the cut-rank functional of Z in dimensions at most two, in f64:
    /// w(Y) plus log2 of the retained ratio times half the perimeter of the hull of all
    /// sites. None if the ratio is zero. It bounds cut ranks, not a decomposition of Z
    /// into several products of wires.
    pub fn functional_lower_bound(&self, bound: &TwoErrorBound) -> Result<Option<f64>> {
        let ratio = bound.retained_rank_ratio();
        if self.space.dimension() > 2 {
            return Err(Error::DimensionMismatch {
                expected: 2,
                actual: self.space.dimension(),
            });
        }
        let length = self.half_perimeter(&self.axis_sites().into_iter().collect())?;
        let weight = self.weighted_length()?;
        Ok((ratio > 0.).then(|| weight + length * ratio.log2()))
    }
}
/// Length of the lower hull of points sorted by x, or of the upper hull in reverse order.
fn chain_length(points: impl Iterator<Item = [f64; 2]>) -> f64 {
    let mut chain: Vec<[f64; 2]> = vec![];
    for p in points {
        while let [.., a, b] = chain[..] {
            let turn = (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0]);
            if turn > 0. {
                break;
            }
            chain.pop();
        }
        chain.push(p);
    }
    let steps = chain.windows(2);
    steps
        .map(|s| (s[1][0] - s[0][0]).hypot(s[1][1] - s[0][1]))
        .sum()
}
