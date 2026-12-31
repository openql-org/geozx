// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Exact linear maps between tensor powers of a free module V = R^d.
use crate::{
    Error, EvaluationLimits, Result,
    algebra::ring::{PrimeField, Ring},
    category::{Monoidal, Morphism, expect_endomorphism},
    tensor_network::{Tensor, volume},
};

/// The ring R, the rank d of V, and limits. `max_edges` bounds tensor factors,
/// `max_entries` components, and `max_work` ring multiplications of one operation.
#[derive(Debug, Clone)]
pub struct LinearContext<R> {
    ring: R,
    dimension: usize,
    limits: EvaluationLimits,
}
impl<R: Ring + Clone + PartialEq> LinearContext<R> {
    pub fn new(ring: R, dimension: usize, limits: EvaluationLimits) -> Result<Self> {
        if dimension == 0 {
            return Err(Error::ShapeMismatch);
        }
        Ok(Self {
            ring,
            dimension,
            limits,
        })
    }
    pub fn ring(&self) -> &R {
        &self.ring
    }
    pub fn dimension(&self) -> usize {
        self.dimension
    }
    pub fn limits(&self) -> EvaluationLimits {
        self.limits
    }
    /// Rank of a tensor power of V, bounded before anything is allocated.
    fn size(&self, factors: usize) -> Result<usize> {
        if factors > self.limits.max_edges {
            return Err(Error::EvaluationLimit);
        }
        let size = volume(std::iter::repeat_n(self.dimension, factors))?;
        self.bounded(Some(size), self.limits.max_entries)
    }
    fn bounded(&self, amount: Option<usize>, limit: usize) -> Result<usize> {
        amount.filter(|&n| n <= limit).ok_or(Error::EvaluationLimit)
    }
    fn work(&self, factors: [usize; 3]) -> Result<usize> {
        let work = factors.iter().try_fold(1usize, |w, &n| w.checked_mul(n));
        self.bounded(work, self.limits.max_work)
    }
    /// Maps over another ring or another V are not arrows of this category.
    fn expect(&self, map: &LinearMap<R>) -> Result<()> {
        if map.ring != self.ring || map.dimension != self.dimension {
            return Err(Error::BoundaryTypeMismatch);
        }
        Ok(())
    }
}

/// A map from V^(x)inputs to V^(x)outputs. Objects are the numbers of tensor factors.
/// Components are row-major with output indices first, and the left factor is the most
/// significant. Equality is equality of maps over the same ring.
#[derive(Debug, Clone, PartialEq)]
pub struct LinearMap<R: Ring> {
    ring: R,
    dimension: usize,
    outputs: usize,
    inputs: usize,
    tensor: Tensor<R::Element>,
}
impl<R: Ring + Clone + PartialEq> LinearMap<R> {
    /// Entries are stored in the canonical form that the ring's multiplication returns.
    pub fn new(
        inputs: usize,
        outputs: usize,
        data: &[R::Element],
        context: &LinearContext<R>,
    ) -> Result<Self> {
        let axes = inputs.saturating_add(outputs);
        if data.len() != context.size(axes)? {
            return Err(Error::ShapeMismatch);
        }
        let one = context.ring.integer(1)?;
        let entries = data.iter().map(|x| context.ring.mul(x, &one));
        let entries = entries.collect::<Result<_>>()?;
        Ok(Self {
            ring: context.ring.clone(),
            dimension: context.dimension,
            outputs,
            inputs,
            tensor: Tensor::new(vec![context.dimension; axes], entries)?,
        })
    }
    /// The basis permutation e_c -> e_image(c).
    fn permutation(
        factors: usize,
        context: &LinearContext<R>,
        image: impl Fn(usize) -> usize,
    ) -> Result<Self> {
        let count = context.size(factors.saturating_mul(2))?;
        let size = context.size(factors)?;
        let mut data = vec![context.ring.integer(0)?; count];
        for column in 0..size {
            data[image(column) * size + column] = context.ring.integer(1)?;
        }
        Self::new(factors, factors, &data, context)
    }
    /// The symmetry x (x) y -> y (x) x of V (x) V.
    pub fn swap(context: &LinearContext<R>) -> Result<Self> {
        let d = context.dimension;
        Self::permutation(2, context, |c| c % d * d + c / d)
    }
    /// Components with the output axes followed by the input axes.
    pub fn tensor(&self) -> &Tensor<R::Element> {
        &self.tensor
    }
    /// Sum of the diagonal entries of an endomorphism.
    pub fn trace(&self) -> Result<R::Element> {
        expect_endomorphism(self, &self.outputs)?;
        let size = volume(std::iter::repeat_n(self.dimension, self.inputs))?;
        let mut total = self.ring.integer(0)?;
        for entry in self.tensor.data().iter().step_by(size + 1) {
            total = self.ring.add(&total, entry)?;
        }
        Ok(total)
    }
    /// Exact ranks of a map T^{ij}_{kl} on V (x) V, flattened as ij|kl, ik|jl, and
    /// il|jk. The ring must be an integral domain. Each rank is a lower bound on tensor
    /// rank, not the tensor rank itself.
    pub fn flattening_profile(&self, max_work: usize) -> Result<[usize; 3]> {
        expect_endomorphism(self, &2)?;
        let mut profile = [0; 3];
        for (rank, partner) in profile.iter_mut().zip(1..) {
            let rows = [0, 1, 2, 3].map(|axis| axis == 0 || axis == partner);
            *rank = self.tensor.flattening_rank(&self.ring, &rows, max_work)?;
        }
        Ok(profile)
    }
}
impl LinearMap<PrimeField> {
    /// Inverse over a field; InvalidUnit if the map is not invertible.
    pub fn inverse(&self, context: &LinearContext<PrimeField>) -> Result<Self> {
        context.expect(self)?;
        expect_endomorphism(self, &self.outputs)?;
        let field = &self.ring;
        let size = context.size(self.inputs)?;
        context.work([size, size, 2 * size])?;
        // Gauss-Jordan elimination on [self | 1].
        let mut rows = vec![];
        for (i, row) in self.tensor.data().chunks(size).enumerate() {
            let unit = (0..size).map(|j| u64::from(i == j));
            rows.push(row.iter().copied().chain(unit).collect::<Vec<_>>());
        }
        for column in 0..size {
            let pivot = (column..size).find(|&r| rows[r][column] != 0);
            rows.swap(column, pivot.ok_or(Error::InvalidUnit)?);
            let scale = field.invert(rows[column][column])?;
            for x in &mut rows[column] {
                *x = field.mul(x, &scale)?;
            }
            let source = rows[column].clone();
            for (r, row) in rows.iter_mut().enumerate() {
                if r == column || row[column] == 0 {
                    continue;
                }
                let factor = field.modulus() - row[column];
                for (x, y) in row.iter_mut().zip(&source) {
                    *x = field.add(x, &field.mul(y, &factor)?)?;
                }
            }
        }
        let data: Vec<_> = rows.iter().flat_map(|row| &row[size..]).copied().collect();
        Self::new(self.inputs, self.outputs, &data, context)
    }
}
impl<R: Ring + Clone + PartialEq> Morphism for LinearMap<R> {
    type Object = usize;
    type Context = LinearContext<R>;
    fn source(&self) -> usize {
        self.inputs
    }
    fn target(&self) -> usize {
        self.outputs
    }
    fn identity(factors: &usize, context: &LinearContext<R>) -> Result<Self> {
        Self::permutation(*factors, context, |c| c)
    }
    fn after(&self, first: &Self, context: &LinearContext<R>) -> Result<Self> {
        context.expect(self)?;
        context.expect(first)?;
        if self.inputs != first.outputs {
            return Err(Error::BoundaryTypeMismatch);
        }
        let ring = &context.ring;
        let count = context.size(self.outputs.saturating_add(first.inputs))?;
        let (inner, columns) = (context.size(self.inputs)?, context.size(first.inputs)?);
        context.work([count, inner, 1])?;
        let mut data = Vec::with_capacity(count);
        for row in self.tensor.data().chunks(inner) {
            for column in 0..columns {
                let mut total = ring.integer(0)?;
                let entries = first.tensor.data()[column..].iter().step_by(columns);
                for (x, y) in row.iter().zip(entries) {
                    total = ring.add(&total, &ring.mul(x, y)?)?;
                }
                data.push(total);
            }
        }
        Self::new(first.inputs, self.outputs, &data, context)
    }
}
impl<R: Ring + Clone + PartialEq> Monoidal for LinearMap<R> {
    fn beside(&self, right: &Self, context: &LinearContext<R>) -> Result<Self> {
        context.expect(self)?;
        context.expect(right)?;
        let outputs = self.outputs.saturating_add(right.outputs);
        let inputs = self.inputs.saturating_add(right.inputs);
        let count = context.size(outputs.saturating_add(inputs))?;
        context.work([count, 1, 1])?;
        let mut data = Vec::with_capacity(count);
        for a in self.tensor.data().chunks(context.size(self.inputs)?) {
            for b in right.tensor.data().chunks(context.size(right.inputs)?) {
                for x in a {
                    for y in b {
                        data.push(context.ring.mul(x, y)?);
                    }
                }
            }
        }
        Self::new(inputs, outputs, &data, context)
    }
}
