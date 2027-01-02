// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! Dense rational matrices and exact elimination.
use super::rational::Rational;
use crate::error::within;
use crate::{Error, EvaluationLimits, Result};

/// A row-major matrix of rational numbers. Zero rows or columns are allowed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RationalMatrix {
    rows: usize,
    columns: usize,
    data: Vec<Rational>,
}
/// Bound the rows, columns, and entries of a result, and the multiplications that it needs.
fn bounded(shape: [usize; 2], steps: usize, limits: EvaluationLimits) -> Result<()> {
    let entries = shape[0].checked_mul(shape[1]);
    let size = entries.map(|n| n.max(shape[0]).max(shape[1]));
    let limit = Error::EvaluationLimit;
    within(size, limits.max_entries, "max_entries", limit)?;
    let work = entries.and_then(|n| n.checked_mul(steps));
    within(work, limits.max_work, "max_work", limit)?;
    Ok(())
}
/// The sum of products of two vectors of one length.
pub(crate) fn dot<'a>(
    left: impl IntoIterator<Item = &'a Rational>,
    right: impl IntoIterator<Item = &'a Rational>,
) -> Result<Rational> {
    let mut pairs = left.into_iter().zip(right);
    pairs.try_fold(Rational::ZERO, |sum, (x, y)| {
        sum.checked_add(x.checked_mul(*y)?)
    })
}
impl RationalMatrix {
    /// A matrix from its entries, row by row.
    pub fn new(rows: usize, columns: usize, data: Vec<Rational>) -> Result<Self> {
        if rows.checked_mul(columns) != Some(data.len()) {
            return Err(Error::ShapeMismatch);
        }
        Ok(Self {
            rows,
            columns,
            data,
        })
    }
    /// A matrix of integers.
    pub fn integers(rows: usize, columns: usize, data: &[i128]) -> Result<Self> {
        let data = data.iter().map(|&n| Rational::integer(n));
        Self::new(rows, columns, data.collect::<Result<_>>()?)
    }
    /// The identity matrix. `max_entries` bounds its size.
    pub fn identity(size: usize, limits: EvaluationLimits) -> Result<Self> {
        bounded([size, size], 1, limits)?;
        let entry = |k: usize| {
            if k.is_multiple_of(size + 1) {
                Rational::ONE
            } else {
                Rational::ZERO
            }
        };
        Self::new(size, size, (0..size * size).map(entry).collect())
    }
    /// The number of rows.
    pub fn rows(&self) -> usize {
        self.rows
    }
    /// The number of columns.
    pub fn columns(&self) -> usize {
        self.columns
    }
    /// The entries, row by row.
    pub fn data(&self) -> &[Rational] {
        &self.data
    }
    pub(crate) fn row(&self, index: usize) -> &[Rational] {
        &self.data[index * self.columns..(index + 1) * self.columns]
    }
    /// The matrix with rows and columns exchanged.
    pub fn transpose(&self) -> Self {
        let entry = |k: usize| self.data[k % self.rows * self.columns + k / self.rows];
        Self {
            rows: self.columns,
            columns: self.rows,
            data: (0..self.data.len()).map(entry).collect(),
        }
    }
    /// The exact sum of two matrices of one shape.
    pub fn add(&self, rhs: &Self) -> Result<Self> {
        if (self.rows, self.columns) != (rhs.rows, rhs.columns) {
            return Err(Error::ShapeMismatch);
        }
        let pairs = self.data.iter().zip(&rhs.data);
        let data = pairs.map(|(x, y)| x.checked_add(*y));
        Self::new(self.rows, self.columns, data.collect::<Result<_>>()?)
    }
    /// The exact product, with `rhs` applied first.
    pub fn multiply(&self, rhs: &Self, limits: EvaluationLimits) -> Result<Self> {
        if self.columns != rhs.rows {
            return Err(Error::ShapeMismatch);
        }
        bounded([self.rows, rhs.columns], self.columns, limits)?;
        let columns = rhs.transpose();
        let cells = (0..self.rows).flat_map(|r| (0..rhs.columns).map(move |c| (r, c)));
        let data = cells.map(|(r, c)| dot(self.row(r), columns.row(c)));
        Self::new(self.rows, rhs.columns, data.collect::<Result<_>>()?)
    }
    /// The image of a column vector.
    pub fn apply(&self, vector: &[Rational]) -> Result<Vec<Rational>> {
        if vector.len() != self.columns {
            return Err(Error::ShapeMismatch);
        }
        (0..self.rows).map(|r| dot(self.row(r), vector)).collect()
    }
    /// The nonzero rows of the reduced echelon form, and the column of each leading one.
    fn reduced(&self, limits: EvaluationLimits) -> Result<(Vec<Vec<Rational>>, Vec<usize>)> {
        bounded(
            [self.rows, self.columns],
            self.rows.min(self.columns),
            limits,
        )?;
        let mut matrix: Vec<_> = (0..self.rows).map(|r| self.row(r).to_vec()).collect();
        let mut pivots = vec![];
        for column in 0..self.columns {
            let rank = pivots.len();
            let found = (rank..self.rows).find(|&r| matrix[r][column] != Rational::ZERO);
            let Some(found) = found else { continue };
            matrix.swap(rank, found);
            let scale = matrix[rank][column].inverse()?;
            for x in &mut matrix[rank] {
                *x = x.checked_mul(scale)?;
            }
            let source = matrix[rank].clone();
            for (r, row) in matrix.iter_mut().enumerate() {
                let factor = row[column].negated();
                if r == rank || factor == Rational::ZERO {
                    continue;
                }
                for (x, y) in row.iter_mut().zip(&source) {
                    *x = x.checked_add(y.checked_mul(factor)?)?;
                }
            }
            pivots.push(column);
        }
        matrix.truncate(pivots.len());
        Ok((matrix, pivots))
    }
    /// The exact rank.
    pub fn rank(&self, limits: EvaluationLimits) -> Result<usize> {
        Ok(self.reduced(limits)?.1.len())
    }
    /// A basis of the vectors that the matrix maps to zero.
    pub fn kernel(&self, limits: EvaluationLimits) -> Result<Vec<Vec<Rational>>> {
        let (matrix, pivots) = self.reduced(limits)?;
        let free = (0..self.columns).filter(|c| !pivots.contains(c));
        let basis = free.map(|c| {
            let mut vector = vec![Rational::ZERO; self.columns];
            vector[c] = Rational::ONE;
            for (row, &pivot) in matrix.iter().zip(&pivots) {
                vector[pivot] = row[c].negated();
            }
            vector
        });
        Ok(basis.collect())
    }
    /// The inverse of a square matrix. A singular matrix is an `InvalidUnit`.
    pub fn inverse(&self, limits: EvaluationLimits) -> Result<Self> {
        let n = self.rows;
        if n != self.columns {
            return Err(Error::ShapeMismatch);
        }
        let identity = Self::identity(n, limits)?;
        let joined = (0..n).flat_map(|r| [self.row(r), identity.row(r)].concat());
        let (rows, pivots) = Self::new(n, 2 * n, joined.collect())?.reduced(limits)?;
        if !pivots.iter().copied().eq(0..n) {
            return Err(Error::InvalidUnit);
        }
        Self::new(
            n,
            n,
            rows.iter().flat_map(|row| &row[n..]).copied().collect(),
        )
    }
}
