// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Oriented planar link diagrams in signed planar-diagram notation.
use super::{Braid, TopologyLimits};
use crate::{Error, Result, disjoint_set::Union};
use std::collections::BTreeMap;

/// Arcs are counterclockwise from the incoming under strand. The outgoing under
/// strand is `arcs[2]`. The over strand runs from `arcs[3]` to `arcs[1]` in a positive
/// crossing and from `arcs[1]` to `arcs[3]` in a negative one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LinkCrossing {
    pub arcs: [usize; 4],
    pub positive: bool,
}
impl LinkCrossing {
    /// Incoming and outgoing arcs of the over strand.
    pub fn over(&self) -> (usize, usize) {
        if self.positive {
            (self.arcs[3], self.arcs[1])
        } else {
            (self.arcs[1], self.arcs[3])
        }
    }
    /// Arc pairs joined by the A smoothing, or by the B smoothing. The A smoothing
    /// joins the regions swept by turning the over strand counterclockwise.
    pub(super) fn smoothing(&self, b_type: bool) -> [(usize, usize); 2] {
        let [a, b, c, d] = self.arcs;
        if b_type {
            [(a, d), (b, c)]
        } else {
            [(a, b), (c, d)]
        }
    }
}
/// A validated diagram on the sphere, with crossing-free circles counted separately.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinkDiagram {
    crossings: Vec<LinkCrossing>,
    free_loops: usize,
}
impl LinkDiagram {
    /// n crossings use arcs 0..2n, each leaving one crossing slot and entering one.
    /// Codes that are not realizable on a sphere are rejected.
    pub fn new(
        crossings: Vec<LinkCrossing>,
        free_loops: usize,
        limits: &TopologyLimits,
    ) -> Result<Self> {
        if crossings.len() > limits.max_crossings || free_loops > limits.max_strands {
            return Err(Error::TopologyLimit);
        }
        let arcs = 2 * crossings.len();
        // used[0] marks arcs entering a crossing and used[1] arcs leaving one.
        let mut used = [vec![false; arcs], vec![false; arcs]];
        for c in &crossings {
            let (over_in, over_out) = c.over();
            for (side, arc) in [(0, c.arcs[0]), (0, over_in), (1, c.arcs[2]), (1, over_out)] {
                if arc >= arcs || std::mem::replace(&mut used[side][arc], true) {
                    return Err(Error::InvalidLinkDiagram);
                }
            }
        }
        let diagram = Self {
            crossings,
            free_loops,
        };
        if !diagram.is_spherical() {
            return Err(Error::InvalidLinkDiagram);
        }
        Ok(diagram)
    }
    /// Euler characteristic: with V crossings, 2V arcs, and C connected pieces, a
    /// spherical rotation system has V + 2C faces.
    fn is_spherical(&self) -> bool {
        let n = self.crossings.len();
        let mut slots = vec![vec![]; 2 * n];
        for (c, crossing) in self.crossings.iter().enumerate() {
            for (s, &arc) in crossing.arcs.iter().enumerate() {
                slots[arc].push(4 * c + s);
            }
        }
        let mut other = vec![0; 4 * n];
        let mut pieces = Union::new(n);
        for ends in &slots {
            other[ends[0]] = ends[1];
            other[ends[1]] = ends[0];
            pieces.join(ends[0] / 4, ends[1] / 4);
        }
        let mut seen = vec![false; 4 * n];
        let mut faces = 0;
        for start in 0..4 * n {
            faces += usize::from(!seen[start]);
            let mut slot = start;
            while !std::mem::replace(&mut seen[slot], true) {
                let end = other[slot];
                slot = end - end % 4 + (end + 1) % 4;
            }
        }
        faces == n + 2 * (0..n).filter(|&c| pieces.root(c) == c).count()
    }
    /// Join each top end of a braid to the bottom end at the same position.
    pub fn closure(braid: &Braid, limits: &TopologyLimits) -> Result<Self> {
        let n = braid.strands();
        let mut current: Vec<_> = (0..n).collect();
        let mut next = n;
        let mut crossings = Vec::with_capacity(braid.word().len());
        for g in braid.word() {
            let i = g.position;
            let (left, right) = (current[i], current[i + 1]);
            let (top_left, top_right) = (next, next + 1);
            next += 2;
            crossings.push(LinkCrossing {
                arcs: if g.positive {
                    [right, top_right, top_left, left]
                } else {
                    [left, right, top_right, top_left]
                },
                positive: g.positive,
            });
            (current[i], current[i + 1]) = (top_left, top_right);
        }
        let mut joined = Union::new(next);
        for (bottom, &top) in current.iter().enumerate() {
            joined.join(bottom, top);
        }
        let mut names = BTreeMap::new();
        for arc in crossings.iter_mut().flat_map(|c| &mut c.arcs) {
            let fresh = names.len();
            *arc = *names.entry(joined.root(*arc)).or_insert(fresh);
        }
        let free = (0..n).filter(|&s| !names.contains_key(&joined.root(s)));
        Self::new(crossings, free.count(), limits)
    }
    pub fn crossings(&self) -> &[LinkCrossing] {
        &self.crossings
    }
    pub fn free_loops(&self) -> usize {
        self.free_loops
    }
    /// Sum of crossing signs.
    pub fn writhe(&self) -> i64 {
        let signs = self
            .crossings
            .iter()
            .map(|c| if c.positive { 1 } else { -1 });
        signs.sum()
    }
    pub fn components(&self) -> usize {
        let arcs = 2 * self.crossings.len();
        let mut strands = Union::new(arcs);
        for c in &self.crossings {
            strands.join(c.arcs[0], c.arcs[2]);
            strands.join(c.arcs[1], c.arcs[3]);
        }
        self.free_loops + (0..arcs).filter(|&a| strands.root(a) == a).count()
    }
    /// Exchange over and under at every crossing.
    pub fn mirror(&self) -> Self {
        let mut result = self.clone();
        for c in &mut result.crossings {
            c.arcs.rotate_left(if c.positive { 3 } else { 1 });
            c.positive = !c.positive;
        }
        result
    }
}
