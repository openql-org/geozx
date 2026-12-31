// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Khovanov homology over a prime field, by explicit sparse elimination.
use super::{LinkDiagram, TopologyLimits};
use crate::{
    Error, Result,
    algebra::{
        laurent::Laurent,
        ring::{PrimeField, Ring},
    },
    disjoint_set::Union,
};
use std::collections::BTreeMap;

/// Dimensions indexed by (homological degree, quantum degree); zeros are omitted.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KhovanovHomology {
    field: PrimeField,
    dimensions: BTreeMap<(i64, i64), usize>,
}
impl KhovanovHomology {
    pub fn field(&self) -> PrimeField {
        self.field
    }
    pub fn dimensions(&self) -> &BTreeMap<(i64, i64), usize> {
        &self.dimensions
    }
    pub fn total_dimension(&self) -> usize {
        self.dimensions.values().sum()
    }
    /// Graded Euler characteristic in q: (q + 1/q) times Jones at t^(1/2) = -q.
    pub fn euler_characteristic(&self) -> Result<Laurent> {
        let term = |(&(i, j), &n): (&(i64, i64), &usize)| {
            let sign = if i % 2 == 0 { 1 } else { -1 };
            (sign * n as i128, j)
        };
        Laurent::new(&self.dimensions.iter().map(term).collect::<Vec<_>>())
    }
}

/// The circles of one complete smoothing. Crossing-free circles come first.
struct State {
    /// Circle containing each arc.
    circle: Vec<usize>,
    /// One arc on each circle that meets a crossing.
    arcs: Vec<usize>,
}
/// A generator: a smoothing state and the set of circles labelled v-.
type Generator = (usize, usize);

/// Compute homology with the Khovanov differential for m and Delta of `Z[x]/(x^2)`.
pub fn khovanov_homology(
    link: &LinkDiagram,
    field: PrimeField,
    limits: &TopologyLimits,
) -> Result<KhovanovHomology> {
    let n = link.crossings().len();
    let free = link.free_loops();
    let mut work = limits.max_work;
    let mut charge = |cost: Option<usize>| -> Result<()> {
        let rest = cost.and_then(|cost| work.checked_sub(cost));
        work = rest.ok_or(Error::TopologyLimit)?;
        Ok(())
    };
    let shift = |bits: usize| u32::try_from(bits).ok().and_then(|b| 1usize.checked_shl(b));
    let states = shift(n).ok_or(Error::TopologyLimit)?;
    charge(states.checked_mul(4 * n + 1))?;
    let states: Vec<_> = (0..states).map(|s| smooth(link, s)).collect();
    // Basis of each (number of B smoothings, unshifted quantum degree).
    let mut bases: BTreeMap<(i64, i64), Vec<Generator>> = BTreeMap::new();
    for (s, state) in states.iter().enumerate() {
        let circles = free + state.arcs.len();
        let labels = shift(circles).ok_or(Error::TopologyLimit)?;
        charge(labels.checked_mul(n + 1))?;
        let height = i64::from(s.count_ones());
        for mask in 0..labels {
            let degree = circles as i64 - 2 * i64::from(mask.count_ones());
            bases
                .entry((height, degree + height))
                .or_default()
                .push((s, mask));
        }
    }
    let mut ranks = BTreeMap::new();
    for (&(height, degree), basis) in &bases {
        let Some(target) = bases.get(&(height + 1, degree)) else {
            continue;
        };
        let columns: BTreeMap<_, _> = target.iter().enumerate().map(|(i, g)| (g, i)).collect();
        let mut pivots: BTreeMap<usize, Vec<(usize, u64)>> = BTreeMap::new();
        for &generator in basis {
            let mut row = BTreeMap::new();
            for (image, sign) in differential(link, &states, free, generator) {
                let entry = row.entry(columns[&image]).or_insert(0);
                *entry = field.add(entry, &field.integer(sign)?)?;
            }
            row.retain(|_, value| *value != 0);
            while let Some((&lead, &value)) = row.iter().next() {
                if let Some(pivot) = pivots.get(&lead) {
                    charge(Some(pivot.len()))?;
                    let scale = field.integer(-i128::from(value))?;
                    for (column, x) in pivot {
                        let entry = row.entry(*column).or_insert(0);
                        *entry = field.add(entry, &field.mul(&scale, x)?)?;
                        if *entry == 0 {
                            row.remove(column);
                        }
                    }
                } else {
                    let inverse = field.invert(value)?;
                    let scaled = row.iter().map(|(&c, x)| Ok((c, field.mul(&inverse, x)?)));
                    pivots.insert(lead, scaled.collect::<Result<_>>()?);
                    break;
                }
            }
        }
        ranks.insert((height, degree), pivots.len());
    }
    let rank = |height, degree| ranks.get(&(height, degree)).copied().unwrap_or(0);
    let negative = link.crossings().iter().filter(|c| !c.positive).count() as i64;
    let positive = n as i64 - negative;
    let mut dimensions = BTreeMap::new();
    for (&(height, degree), basis) in &bases {
        let dimension = basis.len() - rank(height, degree) - rank(height - 1, degree);
        if dimension > 0 {
            let quantum = degree + positive - 2 * negative;
            dimensions.insert((height - negative, quantum), dimension);
        }
    }
    Ok(KhovanovHomology { field, dimensions })
}
fn smooth(link: &LinkDiagram, state: usize) -> State {
    let arcs = 2 * link.crossings().len();
    let mut joined = Union::new(arcs);
    for (i, crossing) in link.crossings().iter().enumerate() {
        for (x, y) in crossing.smoothing(state >> i & 1 == 1) {
            joined.join(x, y);
        }
    }
    let roots: Vec<_> = (0..arcs).map(|arc| joined.root(arc)).collect();
    let arcs: Vec<_> = (0..arcs).filter(|&arc| roots[arc] == arc).collect();
    let position = |root| link.free_loops() + arcs.partition_point(|&arc| arc < root);
    State {
        circle: roots.into_iter().map(position).collect(),
        arcs,
    }
}
fn differential(
    link: &LinkDiagram,
    states: &[State],
    free: usize,
    (s, mask): Generator,
) -> Vec<(Generator, i128)> {
    let mut image = vec![];
    for (i, crossing) in link.crossings().iter().enumerate() {
        if s >> i & 1 == 1 {
            continue;
        }
        let next = s | 1 << i;
        let sign = if (s & ((1 << i) - 1)).count_ones() % 2 == 0 {
            1
        } else {
            -1
        };
        let (old, new) = (&states[s], &states[next]);
        let touched = |state: &State| {
            let mut circles = crossing.arcs.map(|arc| state.circle[arc]).to_vec();
            circles.sort_unstable();
            circles.dedup();
            circles
        };
        let (before, after) = (touched(old), touched(new));
        // Untouched circles keep their labels.
        let mut base = mask & ((1 << free) - 1);
        for (k, &arc) in new.arcs.iter().enumerate() {
            let circle = free + k;
            if !after.contains(&circle) && mask >> old.circle[arc] & 1 == 1 {
                base |= 1 << circle;
            }
        }
        let minus = before.iter().filter(|&&c| mask >> c & 1 == 1).count();
        let bits: Vec<_> = after.iter().map(|&c| 1usize << c).collect();
        let labels = match (&bits[..], minus) {
            // Merge: v+ is the unit and v- v- = 0.
            ([_], 0) => vec![0],
            ([one], 1) => vec![*one],
            ([_], _) => vec![],
            // Split: v+ -> v+ v- + v- v+, and v- -> v- v-.
            (both, 0) => both.to_vec(),
            (both, _) => vec![both.iter().sum()],
        };
        image.extend(labels.into_iter().map(|label| ((next, base | label), sign)));
    }
    image
}
