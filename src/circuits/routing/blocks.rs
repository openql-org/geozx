// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::{CouplingMap, RoutingOptions, RoutingReport, route, route::Builder};
use crate::{
    Error, RationalPhase as P, Result, circuit::Gate, optimization::optimize_local,
    program::Program, rewrite::Verification,
};
use std::collections::BTreeMap;

/// A set of vertices.
type Set = Vec<bool>;
/// Distance between separate components. Sets meet at most two of them, so sums fit in 32 bits.
const FAR: usize = 1 << 24;

#[derive(Debug, Clone)]
pub struct BlockRoutingReport {
    /// `swaps` is zero if the program is synthesized from blocks.
    pub routing: RoutingReport,
    /// CNOT gates that `route` followed by local optimization needs.
    pub cnot_routed: usize,
    /// Blocks of CNOT and phase gates between layers of Hadamard gates.
    pub blocks: usize,
    /// Whether the returned program is synthesized from blocks instead of by `route`.
    pub synthesized: bool,
}
#[derive(Clone, Copy)]
enum BlockGate {
    Cnot { control: usize, target: usize },
    Phase(usize, P),
}
/// CNOT and phase gates on logical wires, followed by Hadamard gates.
#[derive(Clone, Default)]
struct Block {
    gates: Vec<BlockGate>,
    hadamards: Vec<usize>,
}
/// Put every gate into the earliest block that keeps the order on its wires.
fn split(program: &Program) -> Vec<Block> {
    let mut level = vec![0; program.qubits()];
    let mut blocks = vec![Block::default()];
    let hadamard = |blocks: &mut Vec<Block>, level: &mut [usize], qubit: usize| {
        blocks[level[qubit]].hadamards.push(qubit);
        level[qubit] += 1;
        if level[qubit] == blocks.len() {
            blocks.push(Block::default());
        }
    };
    for &gate in program.gates() {
        match gate {
            Gate::Cnot { control, target } => {
                let both = level[control].max(level[target]);
                (level[control], level[target]) = (both, both);
                blocks[both].gates.push(BlockGate::Cnot { control, target });
            }
            Gate::H(qubit) => hadamard(&mut blocks, &mut level, qubit),
            Gate::ZPhase { qubit, phase } => {
                let phase = BlockGate::Phase(qubit, phase);
                blocks[level[qubit]].gates.push(phase);
            }
            Gate::XPhase { qubit, phase } => {
                hadamard(&mut blocks, &mut level, qubit);
                let phase = BlockGate::Phase(qubit, phase);
                blocks[level[qubit]].gates.push(phase);
                hadamard(&mut blocks, &mut level, qubit);
            }
        }
    }
    blocks
}

/// Distances between the vertices of a region, by paths inside it.
struct Region {
    inside: Set,
    distance: Vec<Vec<usize>>,
}
impl Region {
    fn new(map: &CouplingMap, inside: Set, builder: &mut Builder) -> Result<Self> {
        let n = inside.len();
        let mut distance = vec![vec![FAR; n]; n];
        for source in (0..n).filter(|&v| inside[v]) {
            distance[source][source] = 0;
            let mut queue = vec![source];
            let mut next = 0;
            while let Some(&a) = queue.get(next) {
                next += 1;
                builder.charge(1 + map.adjacency[a].len())?;
                for &b in &map.adjacency[a] {
                    if inside[b] && distance[source][b] == FAR {
                        distance[source][b] = distance[source][a] + 1;
                        queue.push(b);
                    }
                }
            }
        }
        Ok(Self { inside, distance })
    }
    /// CNOT gates that reduce the set to one of its vertices along a spanning tree of
    /// shortest paths: one for each vertex removed and two for each vertex passed.
    fn cost(&self, set: &Set, root: Option<usize>) -> usize {
        let mut open: Vec<_> = (0..set.len()).filter(|&v| set[v]).collect();
        let extra = root.filter(|&r| !set[r]);
        open.extend(extra);
        let Some(first) = open.pop() else { return 0 };
        let mut near: Vec<_> = open.iter().map(|&v| self.distance[first][v]).collect();
        let mut total = usize::from(extra.is_some());
        while let Some((k, &d)) = near.iter().enumerate().min_by_key(|&(_, &d)| d) {
            total += 2 * d - 1;
            let v = open.swap_remove(k);
            near.swap_remove(k);
            for (old, &other) in near.iter_mut().zip(&open) {
                *old = (*old).min(self.distance[v][other]);
            }
        }
        total
    }
    fn weight(set: &Set) -> usize {
        let size = set.iter().filter(|&&bit| bit).count() + 1;
        size * size
    }
    /// Whether the other vertices stay as connected as before.
    fn can_remove(&self, map: &CouplingMap, r: usize) -> bool {
        let mut seen = self.inside.clone();
        seen[r] = false;
        let neighbors = map.adjacency[r].iter().copied().filter(|&v| self.inside[v]);
        let Some(start) = neighbors.clone().next() else {
            return true;
        };
        let mut stack = vec![start];
        seen[start] = false;
        while let Some(a) = stack.pop() {
            for &b in &map.adjacency[a] {
                if std::mem::take(&mut seen[b]) {
                    stack.push(b);
                }
            }
        }
        neighbors.into_iter().all(|v| !seen[v])
    }
}

/// What remains of a block, in terms of the current values y on the vertices.
struct State<'a> {
    map: &'a CouplingMap,
    builder: Builder,
    /// The phase p is applied to the parity of y on its set.
    phases: Vec<(Set, P)>,
    /// Logical wire i must carry the parity of y on the set `rows[i]`.
    rows: Vec<Set>,
    /// The dual basis of the rows.
    duals: Vec<Set>,
}
impl State<'_> {
    /// y_target ^= y_control changes the sets of parities and dual sets inversely.
    fn cnot(&mut self, control: usize, target: usize) -> Result<()> {
        self.builder.cnot(self.map, control, target)?;
        let parities = self.phases.iter_mut().map(|(set, _)| set);
        for set in parities.chain(&mut self.rows) {
            set[control] ^= set[target];
        }
        for set in &mut self.duals {
            set[target] ^= set[control];
        }
        Ok(())
    }
    /// Pairs (changed, source) of neighbors with source in the set.
    fn moves(&self, region: &Region, set: &Set) -> Vec<(usize, usize)> {
        let sources = (0..set.len()).filter(|&v| set[v] && region.inside[v]);
        let pairs = sources.flat_map(|v| self.map.adjacency[v].iter().map(move |&u| (u, v)));
        pairs.filter(|&(u, _)| region.inside[u]).collect()
    }
    /// Apply every phase, always shortening a cheapest parity by the CNOT gate that also
    /// helps the others and the rows most.
    fn phases(&mut self, region: &Region, tail: f64) -> Result<()> {
        loop {
            let mut rest = vec![];
            for (set, phase) in std::mem::take(&mut self.phases) {
                if set.iter().filter(|&&bit| bit).count() == 1 {
                    let qubit = set.iter().position(|&bit| bit).unwrap_or(0);
                    self.builder.emit(Gate::ZPhase { qubit, phase })?;
                } else {
                    rest.push((set, phase));
                }
            }
            self.phases = rest;
            let sets = self.phases.iter().map(|(set, _)| set).chain(&self.rows);
            let work = sets.map(Region::weight).fold(0, usize::saturating_add);
            self.builder.charge(work)?;
            let costs = self.phases.iter().map(|(set, _)| region.cost(set, None));
            let costs: Vec<_> = costs.collect();
            let Some(&least) = costs.iter().min() else {
                return Ok(());
            };
            let mut best: Option<(f64, usize, usize)> = None;
            let shortest = costs.iter().position(|&cost| cost == least).unwrap_or(0);
            for (control, target) in self.moves(region, &self.phases[shortest].0) {
                self.builder.charge(work)?;
                let gain = |set: &Set, old: usize| {
                    if !set[target] {
                        return 0.0;
                    }
                    let mut set = set.clone();
                    set[control] ^= true;
                    old as f64 - region.cost(&set, None) as f64
                };
                if gain(&self.phases[shortest].0, least) <= 0.0 {
                    continue;
                }
                let phases = self.phases.iter().zip(&costs);
                let own = phases.map(|((set, _), &cost)| gain(set, cost) / cost as f64);
                let rows = self.rows.iter().filter(|row| row[target]);
                let rows = rows.map(|row| gain(row, region.cost(row, None)));
                let score = own.sum::<f64>() + tail * rows.sum::<f64>();
                if best.is_none_or(|(old, ..)| score > old) {
                    best = Some((score, control, target));
                }
            }
            // A neighbor on a shortest path to the rest of the set always shortens it.
            let (_, control, target) = best.ok_or(Error::NoRoute)?;
            self.cnot(control, target)?;
        }
    }
    /// Make the rows single vertices, one vertex of the coupling graph after another. A
    /// logical wire ends at its goal, or anywhere if there is none.
    fn rows(&mut self, goals: Option<&[usize]>) -> Result<Vec<usize>> {
        let n = self.rows.len();
        let mut places = vec![usize::MAX; n];
        let mut region = Region::new(self.map, vec![true; n], &mut self.builder)?;
        for _ in 0..n {
            let mut best = (usize::MAX, 0, 0);
            for r in (0..n).filter(|&r| region.inside[r]) {
                self.builder.charge(n)?;
                if !region.can_remove(self.map, r) {
                    continue;
                }
                for i in (0..n).filter(|&i| places[i] == usize::MAX) {
                    if goals.is_some_and(|goals| goals[i] != r) {
                        continue;
                    }
                    let sets = [&self.rows[i], &self.duals[i]];
                    self.builder.charge(sets.map(Region::weight).iter().sum())?;
                    let cost = sets.map(|set| region.cost(set, Some(r)));
                    best = best.min((cost[0] + cost[1], i, r));
                }
            }
            let (_, i, r) = best;
            self.reduce(&region, i, r, false)?;
            self.reduce(&region, i, r, true)?;
            places[i] = r;
            let mut inside = region.inside;
            inside[r] = false;
            region = Region::new(self.map, inside, &mut self.builder)?;
        }
        Ok(places)
    }
    /// Reduce row i, or then its dual, to the vertex r.
    fn reduce(&mut self, region: &Region, i: usize, r: usize, dual: bool) -> Result<()> {
        loop {
            let sets = if dual { &self.duals } else { &self.rows };
            let old = region.cost(&sets[i], Some(r));
            if old == 0 {
                return Ok(());
            }
            let work = sets
                .iter()
                .map(Region::weight)
                .fold(0, usize::saturating_add);
            let mut best: Option<(isize, usize, usize)> = None;
            for (changed, source) in self.moves(region, &sets[i]) {
                // The row is already r alone, and the gate must not change it.
                if dual && changed == r {
                    continue;
                }
                self.builder.charge(work)?;
                let sets = if dual { &self.duals } else { &self.rows };
                let mut set = sets[i].clone();
                set[changed] ^= true;
                if region.cost(&set, Some(r)) >= old {
                    continue;
                }
                let others = sets.iter().filter(|set| set[source]).map(|set| {
                    let mut new = set.clone();
                    new[changed] ^= true;
                    region.cost(set, None) as isize - region.cost(&new, None) as isize
                });
                let score = others.sum();
                if best.is_none_or(|(old, ..)| score > old) {
                    best = Some((score, changed, source));
                }
            }
            let (_, changed, source) = best.ok_or(Error::NoRoute)?;
            if dual {
                self.cnot(source, changed)?;
            } else {
                self.cnot(changed, source)?;
            }
        }
    }
}
/// Synthesize all blocks. `free` lets wires stay at new vertices between blocks.
fn synthesize(
    blocks: &[Block],
    map: &CouplingMap,
    options: RoutingOptions,
    (free, tail): (bool, f64),
) -> Result<Builder> {
    let n = map.qubits();
    let mut state = State {
        map,
        builder: Builder::new(options),
        phases: vec![],
        rows: vec![],
        duals: vec![],
    };
    let home: Vec<_> = (0..n).collect();
    let mut places = home.clone();
    let whole = Region::new(map, vec![true; n], &mut state.builder)?;
    for (k, block) in blocks.iter().enumerate() {
        state.builder.charge(n * n)?;
        let unit = |v: usize| (0..n).map(|u| u == v).collect::<Set>();
        state.rows = places.iter().map(|&v| unit(v)).collect();
        state.duals = state.rows.clone();
        let mut phases: BTreeMap<Set, P> = BTreeMap::new();
        for &gate in &block.gates {
            state.builder.charge(n)?;
            match gate {
                BlockGate::Cnot { control, target } => {
                    let row = state.rows[control].clone();
                    let sum = state.rows[target].iter_mut().zip(row);
                    sum.for_each(|(a, b)| *a ^= b);
                    let dual = state.duals[target].clone();
                    let sum = state.duals[control].iter_mut().zip(dual);
                    sum.for_each(|(a, b)| *a ^= b);
                }
                BlockGate::Phase(qubit, phase) => {
                    let sum = phases.entry(state.rows[qubit].clone()).or_default();
                    *sum = sum.checked_add(phase)?;
                }
            }
        }
        state.phases = phases.into_iter().filter(|p| p.1 != P::ZERO).collect();
        state.phases(&whole, tail)?;
        let last = k + 1 == blocks.len();
        let goals = (last || !free).then_some(&home[..]);
        places = state.rows(goals)?;
        for &qubit in &block.hadamards {
            state.builder.emit(Gate::H(places[qubit]))?;
        }
    }
    Ok(state.builder)
}

/// Map a program to a coupling graph by synthesizing whole blocks of CNOT and phase gates
/// along trees of the graph. All wires end at their own positions. The result never has more
/// CNOT gates than `route` followed by local optimization, which is returned otherwise.
pub fn route_blocks(
    program: &Program,
    map: &CouplingMap,
    options: RoutingOptions,
) -> Result<BlockRoutingReport> {
    let unverified = RoutingOptions {
        verification: Verification::NotRequested,
        ..options
    };
    let mut routed = route(program, map, unverified)?;
    let mut left = options.max_work - routed.work_consumed;
    routed.program = clean(&routed.program, map, options)?;
    let cost = |program: &Program| (program.cnot_count(), program.gates().len());
    let cnot_routed = routed.program.cnot_count();
    let (mut best, mut synthesized) = (routed.program.clone(), false);
    let blocks = split(program);
    for policy in [(false, 0.0), (true, 0.0), (false, 0.1), (true, 0.1)] {
        let options = RoutingOptions {
            max_work: left,
            ..unverified
        };
        let result = synthesize(&blocks, map, options, policy)?.finish(program)?;
        left -= result.work_consumed;
        let candidate = clean(&result.program, map, options)?;
        if cost(&candidate) < cost(&best) {
            (best, synthesized) = (candidate, true);
            routed.swaps = 0;
            routed.direction_reversals = result.direction_reversals;
            routed.added_hadamards = result.added_hadamards;
        }
    }
    let mut builder = Builder::new(options);
    builder.gates = best.gates().to_vec();
    let verified = builder.finish(program)?;
    Ok(BlockRoutingReport {
        routing: RoutingReport {
            swaps: routed.swaps,
            direction_reversals: routed.direction_reversals,
            added_hadamards: routed.added_hadamards,
            work_consumed: options.max_work - left,
            ..verified
        },
        cnot_routed,
        blocks: blocks.len(),
        synthesized,
    })
}
/// Local optimization, unless it uses a missing coupling.
fn clean(program: &Program, map: &CouplingMap, options: RoutingOptions) -> Result<Program> {
    let result = optimize_local(program, options.limits)?.program;
    let native = result.gates().iter().all(|gate| match *gate {
        Gate::Cnot { control, target } => map.allows(control, target),
        _ => true,
    });
    Ok(if native { result } else { program.clone() })
}
