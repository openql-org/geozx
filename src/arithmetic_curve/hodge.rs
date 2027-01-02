// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! Semidefinite forms, finite cochain complexes with metrics, and spectra on circles.
use super::Monodromy;
use crate::{
    Cyclotomic8, Error, EvaluationLimits, RationalPhase, Result,
    algebra::{
        rational::Rational,
        rational_matrix::{RationalMatrix, dot},
        ring::CyclotomicRing,
    },
    numeric::Complex64,
};
use std::f64::consts::PI;

/// A symmetric positive semidefinite form on Q^n with the metric on its quotient by the null
/// space.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GramForm {
    matrix: RationalMatrix,
    basis: Vec<usize>,
    metric: RationalMatrix,
    projection: RationalMatrix,
}
impl GramForm {
    /// Certify the form by symmetric elimination. A matrix that is not symmetric, or whose form
    /// takes a negative value, is an `InvalidMetric`.
    pub fn new(matrix: RationalMatrix, limits: EvaluationLimits) -> Result<Self> {
        let n = matrix.rows();
        if matrix.transpose() != matrix {
            return Err(Error::InvalidMetric);
        }
        if n.checked_pow(3).is_none_or(|work| work > limits.max_work) {
            return Err(Error::EvaluationLimit);
        }
        let mut rest: Vec<_> = (0..n).map(|r| matrix.row(r).to_vec()).collect();
        let mut basis = vec![];
        for k in 0..n {
            let source = rest[k].clone();
            if source[k].numerator() < 0 {
                return Err(Error::InvalidMetric);
            }
            if source[k] == Rational::ZERO {
                // In a semidefinite form a vector of value zero is orthogonal to all others.
                if source[k..].iter().any(|&x| x != Rational::ZERO) {
                    return Err(Error::InvalidMetric);
                }
                continue;
            }
            basis.push(k);
            let scale = source[k].inverse()?.negated();
            for row in &mut rest[k + 1..] {
                let factor = row[k].checked_mul(scale)?;
                for (x, y) in row.iter_mut().zip(&source) {
                    *x = x.checked_add(y.checked_mul(factor)?)?;
                }
            }
        }
        let select = |columns: &[usize]| {
            let rows = basis.iter().map(|&r| matrix.row(r));
            let entries = rows.flat_map(|row| columns.iter().map(|&c| row[c]));
            RationalMatrix::new(basis.len(), columns.len(), entries.collect())
        };
        let metric = select(&basis)?;
        let all: Vec<_> = (0..n).collect();
        let projection = metric.inverse(limits)?.multiply(&select(&all)?, limits)?;
        Ok(Self {
            matrix,
            basis,
            metric,
            projection,
        })
    }
    /// The standard form on Q^n.
    pub fn standard(size: usize, limits: EvaluationLimits) -> Result<Self> {
        Self::new(RationalMatrix::identity(size, limits)?, limits)
    }
    /// The matrix of the form.
    pub fn matrix(&self) -> &RationalMatrix {
        &self.matrix
    }
    /// The value of the form on two vectors.
    pub fn pairing(&self, x: &[Rational], y: &[Rational]) -> Result<Rational> {
        let image = self.matrix.apply(y)?;
        if x.len() != image.len() {
            return Err(Error::ShapeMismatch);
        }
        dot(x, &image)
    }
    /// The standard basis vectors whose classes form a basis of the quotient. Their number is
    /// the rank of the form.
    pub fn quotient_basis(&self) -> &[usize] {
        &self.basis
    }
    /// The positive definite matrix of the form in that basis.
    pub fn quotient_metric(&self) -> &RationalMatrix {
        &self.metric
    }
    /// The matrix that takes a vector to the coordinates of its class in that basis.
    pub fn projection(&self) -> &RationalMatrix {
        &self.projection
    }
    /// A basis of the null space.
    pub fn null_space(&self, limits: EvaluationLimits) -> Result<Vec<Vec<Rational>>> {
        self.projection.kernel(limits)
    }
}

/// A complex C^0 -> C^1 -> ... of rational vector spaces with positive definite metrics.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CochainComplex {
    differentials: Vec<RationalMatrix>,
    metrics: Vec<GramForm>,
    betti: Vec<usize>,
}
impl CochainComplex {
    /// The differentials d_j: C^j -> C^(j+1) and one metric for each space. Shapes that do not
    /// fit, or d_(j+1) d_j different from zero, are an `InvalidCochainComplex`. A metric with a
    /// null space is an `InvalidMetric`.
    pub fn new(
        differentials: Vec<RationalMatrix>,
        metrics: Vec<GramForm>,
        limits: EvaluationLimits,
    ) -> Result<Self> {
        let sizes: Vec<_> = metrics.iter().map(|m| m.matrix.rows()).collect();
        let fits = |(j, d): (usize, &RationalMatrix)| [d.columns(), d.rows()] == sizes[j..j + 2];
        if sizes.len() != differentials.len() + 1 || !differentials.iter().enumerate().all(fits) {
            return Err(Error::InvalidCochainComplex);
        }
        if metrics.iter().any(|m| m.basis.len() < m.matrix.rows()) {
            return Err(Error::InvalidMetric);
        }
        for pair in differentials.windows(2) {
            let square = pair[1].multiply(&pair[0], limits)?;
            if square.data().iter().any(|&x| x != Rational::ZERO) {
                return Err(Error::InvalidCochainComplex);
            }
        }
        let mut betti = sizes;
        for (j, d) in differentials.iter().enumerate() {
            let rank = d.rank(limits)?;
            betti[j] -= rank;
            betti[j + 1] -= rank;
        }
        Ok(Self {
            differentials,
            metrics,
            betti,
        })
    }
    /// The dimensions of the cohomology spaces ker d_j / im d_(j-1), in order.
    pub fn betti_numbers(&self) -> &[usize] {
        &self.betti
    }
    /// The adjoint C^(j+1) -> C^j of d_j for the metrics. A degree without a differential is
    /// an `InvalidCochainComplex`.
    pub fn adjoint(&self, degree: usize, limits: EvaluationLimits) -> Result<RationalMatrix> {
        let d = self.differentials.get(degree);
        let d = d.ok_or(Error::InvalidCochainComplex)?;
        let image = d
            .transpose()
            .multiply(&self.metrics[degree + 1].matrix, limits)?;
        let inverse = self.metrics[degree].matrix.inverse(limits)?;
        inverse.multiply(&image, limits)
    }
    /// The Laplacian d d* + d* d on C^j. A degree that does not exist is an
    /// `InvalidCochainComplex`.
    pub fn laplacian(&self, degree: usize, limits: EvaluationLimits) -> Result<RationalMatrix> {
        let size = self.metrics.get(degree).map(|m| m.matrix.rows());
        let size = size.ok_or(Error::InvalidCochainComplex)?;
        let mut total = RationalMatrix::new(size, size, vec![Rational::ZERO; size * size])?;
        if let Some(d) = self.differentials.get(degree) {
            total = total.add(&self.adjoint(degree, limits)?.multiply(d, limits)?)?;
        }
        if degree > 0 {
            let adjoint = self.adjoint(degree - 1, limits)?;
            total = total.add(&self.differentials[degree - 1].multiply(&adjoint, limits)?)?;
        }
        Ok(total)
    }
    /// A basis of the kernel of the Laplacian. Each cohomology class contains exactly one
    /// harmonic vector.
    pub fn harmonic(&self, degree: usize, limits: EvaluationLimits) -> Result<Vec<Vec<Rational>>> {
        self.laplacian(degree, limits)?.kernel(limits)
    }
}

impl Monodromy<CyclotomicRing> {
    /// The phases of the eigenvalues with multiplicity, in ascending order from 0 to 2 pi. The
    /// map must be unitary, or it is an `InvalidLocalSystem`. An eigenvalue that is not an
    /// eighth root of unity is an `UnsupportedPhase`.
    pub fn eigenphases(&self) -> Result<Vec<RationalPhase>> {
        if !self.is_unitary()? {
            return Err(Error::InvalidLocalSystem);
        }
        // The same coefficients, with the highest power of x first, are those of det(x - A).
        let mut polynomial = self.forward().characteristic_polynomial(self.context())?;
        let mut phases = vec![];
        for power in 0..8 {
            let root = Cyclotomic8::omega(power);
            while polynomial.len() > 1 {
                let mut value = Cyclotomic8::ZERO;
                let mut quotient = vec![];
                for &c in &polynomial {
                    value = value.checked_mul(root)?.checked_add(c)?;
                    quotient.push(value);
                }
                if value != Cyclotomic8::ZERO {
                    break;
                }
                quotient.pop();
                polynomial = quotient;
                phases.push(RationalPhase::new(i128::from(power), 4)?);
            }
        }
        if polynomial.len() > 1 {
            return Err(Error::UnsupportedPhase);
        }
        Ok(phases)
    }
}
/// Frequencies of D = -i d/dx on sections over a circle of length L that satisfy
/// f(x + L) = A f(x), for a unitary map A with given eigenvalues.
#[derive(Debug, Clone, PartialEq)]
pub struct CircleSpectrum {
    frequencies: Vec<f64>,
}
impl CircleSpectrum {
    /// The frequencies (a + 2 pi k) / L for abs(k) <= `cutoff` and every eigenvalue exp(i a)
    /// with -pi < a <= pi. The choice of a matters only at the cutoff. A period that is not
    /// positive and finite is an `InvalidScale`, and `max_entries` bounds the result.
    pub fn new(
        period: f64,
        phases: &[RationalPhase],
        cutoff: u32,
        limits: EvaluationLimits,
    ) -> Result<Self> {
        if !period.is_finite() || period <= 0. {
            return Err(Error::InvalidScale);
        }
        let count = (2 * u64::from(cutoff) + 1).checked_mul(phases.len() as u64);
        if count.is_none_or(|n| n > limits.max_entries as u64) {
            return Err(Error::EvaluationLimit);
        }
        let mut frequencies = vec![];
        for phase in phases {
            let turns = phase.numerator() as f64 / phase.denominator() as f64;
            let angle = if turns > 1. { turns - 2. } else { turns };
            for k in -i64::from(cutoff)..=i64::from(cutoff) {
                let frequency = PI * (angle + 2. * k as f64) / period;
                frequencies.push(Complex64::new(frequency, 0.)?.re);
            }
        }
        frequencies.sort_by(f64::total_cmp);
        Ok(Self { frequencies })
    }
    /// The frequencies with multiplicity, in ascending order.
    pub fn frequencies(&self) -> &[f64] {
        &self.frequencies
    }
    /// The trace of exp(i t D) on the span of the modes up to the cutoff.
    pub fn flow_trace(&self, time: f64) -> Result<Complex64> {
        let mut total = Complex64::ZERO;
        for frequency in &self.frequencies {
            let angle = frequency * time;
            total = total.checked_add(Complex64::new(angle.cos(), angle.sin())?)?;
        }
        Ok(total)
    }
    /// The finite product of s - 1/2 - i x over the frequencies x. It is a characteristic
    /// polynomial and not a regularized determinant.
    pub fn determinant(&self, s: Complex64) -> Result<Complex64> {
        let mut product = Complex64::ONE;
        for frequency in &self.frequencies {
            product = product.checked_mul(Complex64::new(s.re - 0.5, s.im - frequency)?)?;
        }
        Ok(product)
    }
}
