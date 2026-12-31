// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Shared exact Pauli products in one phase convention.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Pauli {
    I,
    X,
    Y,
    Z,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedPauli {
    pub negative: bool,
    pub axes: Vec<Pauli>,
}
// i^phase X^x Z^z, with all X factors preceding all Z factors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PauliRow {
    pub(crate) x: Vec<bool>,
    pub(crate) z: Vec<bool>,
    pub(crate) phase: u8,
}
impl PauliRow {
    pub(crate) fn identity(n: usize) -> Self {
        Self {
            x: vec![false; n],
            z: vec![false; n],
            phase: 0,
        }
    }
    pub(crate) fn observable(axes: &[Pauli]) -> Self {
        let mut row = Self::identity(axes.len());
        for (q, &axis) in axes.iter().enumerate() {
            row.x[q] = matches!(axis, Pauli::X | Pauli::Y);
            row.z[q] = matches!(axis, Pauli::Z | Pauli::Y);
            row.phase = (row.phase + u8::from(axis == Pauli::Y)) % 4;
        }
        row
    }
    pub(crate) fn anticommutes(&self, other: &Self) -> bool {
        self.x
            .iter()
            .zip(&self.z)
            .zip(other.x.iter().zip(&other.z))
            .fold(false, |p, ((&x, &z), (&a, &b))| p ^ (x & b) ^ (z & a))
    }
    pub(crate) fn multiply(&mut self, other: &Self) {
        let crossing = self
            .z
            .iter()
            .zip(&other.x)
            .fold(false, |p, (&z, &x)| p ^ (z & x));
        self.phase = (self.phase + other.phase + 2 * u8::from(crossing)) % 4;
        for (x, &other) in self.x.iter_mut().zip(&other.x) {
            *x ^= other;
        }
        for (z, &other) in self.z.iter_mut().zip(&other.z) {
            *z ^= other;
        }
    }
    pub(crate) fn h(&mut self, q: usize) {
        self.phase = (self.phase + 2 * u8::from(self.x[q] & self.z[q])) % 4;
        std::mem::swap(&mut self.x[q], &mut self.z[q]);
    }
    pub(crate) fn s(&mut self, q: usize) {
        self.phase = (self.phase + u8::from(self.x[q])) % 4;
        self.z[q] ^= self.x[q];
    }
    pub(crate) fn signed(&self) -> SignedPauli {
        let axes: Vec<_> = self
            .x
            .iter()
            .zip(&self.z)
            .map(|(&x, &z)| match (x, z) {
                (false, false) => Pauli::I,
                (true, false) => Pauli::X,
                (true, true) => Pauli::Y,
                (false, true) => Pauli::Z,
            })
            .collect();
        let ys = (axes.iter().filter(|&&a| a == Pauli::Y).count() % 4) as u8;
        SignedPauli {
            negative: (self.phase + 4 - ys) % 4 == 2,
            axes,
        }
    }
}
