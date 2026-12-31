// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Independent bounded linear algebra over GF(2) for explicit quantum-state models.
use crate::{Error, Result};

#[derive(Debug, Clone, Copy)]
pub struct RankLimits {
    pub max_entries: usize,
    pub max_work: usize,
}
impl Default for RankLimits {
    fn default() -> Self {
        Self {
            max_entries: 1_000_000,
            max_work: 10_000_000,
        }
    }
}

/// Dense row-major binary matrix; zero rows or columns are supported explicitly.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BinaryMatrix {
    rows: usize,
    columns: usize,
    data: Vec<u8>,
}
fn entry_count(rows: usize, columns: usize, limits: RankLimits) -> Result<usize> {
    let count = rows.checked_mul(columns).ok_or(Error::RankLimit)?;
    if count > limits.max_entries {
        return Err(Error::RankLimit);
    }
    Ok(count)
}
impl BinaryMatrix {
    pub fn new(rows: usize, columns: usize, data: Vec<u8>, limits: RankLimits) -> Result<Self> {
        if data.len() != entry_count(rows, columns, limits)? {
            return Err(Error::ShapeMismatch);
        }
        if data.iter().any(|&bit| bit > 1) {
            return Err(Error::InvalidBinaryMatrix);
        }
        Ok(Self {
            rows,
            columns,
            data,
        })
    }
    pub fn rows(&self) -> usize {
        self.rows
    }
    pub fn columns(&self) -> usize {
        self.columns
    }
    pub fn data(&self) -> &[u8] {
        &self.data
    }
    pub fn get(&self, row: usize, column: usize) -> Option<u8> {
        if row >= self.rows || column >= self.columns {
            return None;
        }
        self.data.get(row * self.columns + column).copied()
    }
    /// Row elimination by XOR; no floating-point pivots or external engines.
    pub fn rank(&self, limits: RankLimits) -> Result<usize> {
        let count = entry_count(self.rows, self.columns, limits)?;
        if count == 0 {
            return Ok(0);
        }
        if count
            .checked_mul(self.rows.min(self.columns))
            .is_none_or(|work| work > limits.max_work)
        {
            return Err(Error::RankLimit);
        }
        let mut data = self.data.clone();
        let mut rank = 0;
        for column in 0..self.columns {
            let Some(pivot) = (rank..self.rows).find(|&row| data[row * self.columns + column] == 1)
            else {
                continue;
            };
            for c in 0..self.columns {
                data.swap(rank * self.columns + c, pivot * self.columns + c);
            }
            for row in rank + 1..self.rows {
                if data[row * self.columns + column] == 1 {
                    for c in column..self.columns {
                        data[row * self.columns + c] ^= data[rank * self.columns + c];
                    }
                }
            }
            rank += 1;
            if rank == self.rows {
                break;
            }
        }
        Ok(rank)
    }
    pub(crate) fn submatrix(
        &self,
        rows: &[usize],
        columns: &[usize],
        limits: RankLimits,
    ) -> Result<Self> {
        let count = entry_count(rows.len(), columns.len(), limits)?;
        if rows.iter().any(|&r| r >= self.rows) || columns.iter().any(|&c| c >= self.columns) {
            return Err(Error::InvalidCut);
        }
        let mut data = Vec::with_capacity(count);
        for &row in rows {
            for &column in columns {
                data.push(self.data[row * self.columns + column]);
            }
        }
        Self::new(rows.len(), columns.len(), data, limits)
    }
}

#[cfg(test)]
#[path = "../../tests/unit/binary.rs"]
mod tests;
