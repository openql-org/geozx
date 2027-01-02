// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Circuit extraction from the outputs, turning phase gadgets into ordinary spiders
//! by pivots when the frontier reaches them.
use super::Net;
use crate::{
    Cyclotomic8 as C, Error, RationalPhase as P, Result,
    circuit::Gate,
    program::{Program, ProgramLimits},
};
use std::collections::BTreeMap;

/// Gates in reverse application order, bounded while they are collected.
struct Tail {
    gates: Vec<Gate>,
    limit: usize,
}
impl Tail {
    fn push(&mut self, gate: Gate) -> Result<()> {
        // Two adjacent equal self-inverse gates cancel.
        if self.gates.last() == Some(&gate) && matches!(gate, Gate::H(_) | Gate::Cnot { .. }) {
            self.gates.pop();
            return Ok(());
        }
        if self.gates.len() == self.limit {
            return Err(Error::ProgramLimit(Some("max_gates")));
        }
        self.gates.push(gate);
        Ok(())
    }
    fn cnot(&mut self, control: usize, target: usize) -> Result<()> {
        self.push(Gate::Cnot { control, target })
    }
}
impl Net {
    /// Write a diagram with equally many inputs and outputs as an exact program.
    pub fn extract(mut self, limits: ProgramLimits) -> Result<Program> {
        let n = self.inputs;
        if self.ends.len() != 2 * n {
            return Err(Error::BoundaryTypeMismatch);
        }
        let mut tail = Tail {
            gates: vec![],
            limit: limits.max_gates,
        };
        // A closed spider is the number 1 + exp(i pi phase).
        let closed = |&i: &usize| self.near[i].is_empty() && self.internal(i);
        for i in self.spiders().filter(closed).collect::<Vec<_>>() {
            let value = C::ONE.checked_add(C::from_phase(self.phases[i])?)?;
            self.scalar = self.scalar.checked_mul(value)?;
            self.remove(i)?;
        }
        // Dedicated zero-phase spiders at every end.
        for boundary in 0..2 * n {
            self.space_end(boundary)?;
        }
        while self.clean_frontier(&mut tail)? {
            if self.pivot_frontier_gadget()? || self.advance(&mut tail)? {
                continue;
            }
            self.eliminate(&mut tail)?;
            if !self.advance(&mut tail)? {
                return Err(Error::ExtractionStalled);
            }
        }
        // Each wire is now one spider joining an input to an output.
        let mut source = vec![];
        for q in 0..n {
            let spider = self.ends[n + q].spider;
            let input = self.attached[spider].iter().copied().find(|&b| b < n);
            let alone = self.near[spider].is_empty() && self.attached[spider].len() == 2;
            let input = input.filter(|_| alone).ok_or(Error::ExtractionStalled)?;
            if self.ends[input].hadamard {
                tail.push(Gate::H(q))?;
            }
            source.push(input);
        }
        if self.spiders().count() != n {
            return Err(Error::ExtractionStalled);
        }
        for q in 0..n {
            while source[q] != q {
                let r = source[q];
                tail.cnot(q, r)?;
                tail.cnot(r, q)?;
                tail.cnot(q, r)?;
                source.swap(q, r);
            }
        }
        tail.gates.reverse();
        let mut program = Program::new(n, tail.gates, limits)?;
        program.multiply_scalar(self.scalar)?;
        program.multiply_factor(self.factor)?;
        Ok(program)
    }
    fn frontier(&self, q: usize) -> usize {
        self.ends[self.inputs + q].spider
    }
    /// Emit frontier Hadamards, phases, and CZ gates. False if no frontier spider
    /// has a neighbor left.
    fn clean_frontier(&mut self, tail: &mut Tail) -> Result<bool> {
        let n = self.inputs;
        let wires: BTreeMap<_, _> = (0..n).map(|q| (self.frontier(q), q)).collect();
        // A CZ needs both of its wires in the spider basis, so Hadamards come first.
        for q in 0..n {
            if std::mem::take(&mut self.ends[n + q].hadamard) {
                tail.push(Gate::H(q))?;
            }
        }
        for (&f, &q) in &wires {
            let phase = std::mem::take(&mut self.phases[f]);
            if phase != P::ZERO {
                tail.push(Gate::ZPhase { qubit: q, phase })?;
            }
            for g in self.near[f].range(f..).copied().collect::<Vec<_>>() {
                if let Some(&r) = wires.get(&g) {
                    // A normalized H edge is CZ / sqrt(2).
                    self.toggle(f, g)?;
                    self.scale(-1, P::ZERO)?;
                    tail.push(Gate::H(r))?;
                    tail.cnot(q, r)?;
                    tail.push(Gate::H(r))?;
                }
            }
        }
        Ok(wires.keys().any(|&f| !self.near[f].is_empty()))
    }
    /// Frontier rows usable for elimination: wires that have not reached an input.
    fn open_wires(&self) -> Vec<usize> {
        let n = self.inputs;
        let open = |&q: &usize| self.attached[self.frontier(q)].iter().all(|&b| b >= n);
        (0..n).filter(open).collect()
    }
    fn pivot_frontier_gadget(&mut self) -> Result<bool> {
        for q in self.open_wires() {
            let f = self.frontier(q);
            self.charge(self.near[f].len())?;
            let axel = self.near[f].iter().copied();
            let axel = axel
                .filter(|&a| self.pauli(a) && self.leaf(a).is_some())
                .min();
            if let Some(axel) = axel {
                self.space_end(self.inputs + q)?;
                self.pivot(axel, f)?;
                return Ok(true);
            }
        }
        Ok(false)
    }
    /// Move every wire whose frontier spider has exactly one neighbor through it.
    fn advance(&mut self, tail: &mut Tail) -> Result<bool> {
        let mut moved = false;
        for q in self.open_wires() {
            let f = self.frontier(q);
            let next = self.near[f].first().copied();
            let Some(next) = next.filter(|_| self.near[f].len() == 1) else {
                continue;
            };
            // Another wire may have reached the same spider in this pass.
            if self.attached[next].iter().any(|&b| b >= self.inputs) {
                continue;
            }
            tail.push(Gate::H(q))?;
            self.move_end(self.inputs + q, next, false);
            self.remove(f)?;
            moved = true;
        }
        Ok(moved)
    }
    /// Give one frontier spider a single neighbor, using the fewest row additions among
    /// the unit rows of the reduced biadjacency matrix. CNOT with control a and target
    /// b after the remaining diagram adds the neighborhood of b to that of a.
    fn eliminate(&mut self, tail: &mut Tail) -> Result<()> {
        let wires = self.open_wires();
        let near = |q: usize| &self.near[self.frontier(q)];
        let mut columns = BTreeMap::new();
        for &j in wires.iter().flat_map(|&q| near(q)) {
            let next = columns.len();
            columns.entry(j).or_insert(next);
        }
        // Each row holds its columns, then the original rows that sum to it.
        let split = columns.len().div_ceil(64);
        let words = split + wires.len().div_ceil(64);
        let mut rows: Vec<Vec<u64>> = vec![];
        for (k, &q) in wires.iter().enumerate() {
            let mut row = vec![0; words];
            for j in near(q) {
                row[columns[j] / 64] |= 1 << (columns[j] % 64);
            }
            row[split + k / 64] |= 1 << (k % 64);
            rows.push(row);
        }
        self.charge(rows.len().saturating_mul(rows.len()).saturating_mul(words))?;
        let mut rank = 0;
        for column in 0..columns.len() {
            let has = |row: &Vec<u64>| row[column / 64] >> (column % 64) & 1 == 1;
            let Some(pivot) = (rank..rows.len()).find(|&r| has(&rows[r])) else {
                continue;
            };
            rows.swap(rank, pivot);
            let source = rows[rank].clone();
            for (r, row) in rows.iter_mut().enumerate() {
                if r != rank && has(row) {
                    for (word, other) in row.iter_mut().zip(&source) {
                        *word ^= other;
                    }
                }
            }
            rank += 1;
        }
        let weight = |words: &[u64]| words.iter().map(|w| w.count_ones()).sum::<u32>();
        let units = rows.iter().filter(|row| weight(&row[..split]) == 1);
        let Some(best) = units.min_by_key(|row| weight(&row[split..])) else {
            return Ok(());
        };
        let used = |&k: &usize| best[split + k / 64] >> (k % 64) & 1 == 1;
        let mut sum: Vec<_> = (0..wires.len()).filter(used).map(|k| wires[k]).collect();
        // Replacing the largest row removes the most edges.
        sum.sort_by_key(|&q| self.near[self.frontier(q)].len());
        // Independent original rows make every combination nonempty.
        let target = sum.pop().ok_or(Error::ExtractionStalled)?;
        for q in sum {
            let source: Vec<_> = self.near[self.frontier(q)].iter().copied().collect();
            let mut edges = 0;
            for j in source {
                let added = self.toggle(self.frontier(target), j)?;
                edges += if added { 1 } else { -1 };
            }
            self.scale(edges, P::ZERO)?;
            tail.cnot(target, q)?;
        }
        Ok(())
    }
}
