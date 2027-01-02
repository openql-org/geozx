// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Rank decompositions of diagrams and a reproducible annealing search.
//!
//! Every tree edge separates the nodes into two parts; its cut rank is the rank over
//! F_2 of the adjacency matrix between them. The width is the largest cut rank, an
//! exact upper bound on the rank-width of the graph.
use crate::{Error, Graph, NodeId, Result, random::Random};
use std::collections::BTreeMap;

/// A rooted binary tree. The root only fixes a notation; width does not depend on it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RankTree {
    Leaf(NodeId),
    Join(Box<RankTree>, Box<RankTree>),
}
impl RankTree {
    pub fn join(left: Self, right: Self) -> Self {
        Self::Join(Box::new(left), Box::new(right))
    }
    /// Join the leaves in a balanced tree, keeping their order.
    pub fn balanced(leaves: &[NodeId]) -> Result<Self> {
        match leaves {
            [] => Err(Error::InvalidCut),
            [leaf] => Ok(Self::Leaf(*leaf)),
            _ => {
                let (left, right) = leaves.split_at(leaves.len() / 2);
                Ok(Self::join(Self::balanced(left)?, Self::balanced(right)?))
            }
        }
    }
    pub fn leaves(&self) -> Vec<NodeId> {
        let mut leaves = vec![];
        let mut stack = vec![self];
        while let Some(tree) = stack.pop() {
            match tree {
                Self::Leaf(node) => leaves.push(*node),
                Self::Join(left, right) => stack.extend([&**right, &**left]),
            }
        }
        leaves
    }
    /// The width for a graph whose nodes are exactly the leaves. Edges count modulo
    /// two regardless of their kind; self-loops do not cross a cut.
    pub fn width(&self, graph: &Graph, max_work: usize) -> Result<usize> {
        Ok(Search::new(self, graph, max_work)?.cost().0)
    }
}
#[derive(Debug, Clone, Copy)]
pub struct RankAnnealingOptions {
    pub seed: u64,
    pub iterations: usize,
    /// Positive temperatures; the current one is multiplied by `cooling` per step.
    pub initial_temperature: f64,
    pub minimum_temperature: f64,
    pub cooling: f64,
    /// Matrix row operations.
    pub max_work: usize,
}
impl Default for RankAnnealingOptions {
    fn default() -> Self {
        Self {
            seed: 0,
            iterations: 20_000,
            initial_temperature: 2.,
            minimum_temperature: 0.01,
            cooling: 0.9995,
            max_work: 1_000_000_000,
        }
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RankAnnealingReport {
    /// The best tree visited; it need not be optimal.
    pub tree: RankTree,
    pub initial_width: usize,
    pub width: usize,
    pub accepted: usize,
}
/// Improve a decomposition by exchanging disjoint subtrees.
pub fn anneal_rank_width(
    graph: &Graph,
    initial: &RankTree,
    options: RankAnnealingOptions,
) -> Result<RankAnnealingReport> {
    let positive = |x: f64| x.is_finite() && x > 0.;
    if !positive(options.initial_temperature)
        || !positive(options.minimum_temperature)
        || !(positive(options.cooling) && options.cooling <= 1.)
    {
        return Err(Error::InvalidAnnealingSettings);
    }
    let mut search = Search::new(initial, graph, options.max_work)?;
    let mut random = Random(options.seed);
    let mut temperature = options.initial_temperature;
    let mut accepted = 0;
    let initial_width = search.cost().0;
    let mut best = (search.cost(), search.children.clone());
    let mut energy = search.energy();
    for _ in 0..options.iterations {
        temperature = (temperature * options.cooling).max(options.minimum_temperature);
        let [a, b] = [0; 2].map(|_| random.below(search.children.len()));
        if search.related(a, b) {
            continue;
        }
        search.exchange(a, b)?;
        let next = search.energy();
        if next > energy && random.unit() >= ((energy - next) / temperature).exp() {
            search.exchange(a, b)?;
            continue;
        }
        energy = next;
        accepted += 1;
        if search.cost() < best.0 {
            best = (search.cost(), search.children.clone());
        }
    }
    search.children = best.1;
    Ok(RankAnnealingReport {
        tree: search.tree(0),
        initial_width,
        width: best.0.0,
        accepted,
    })
}
#[derive(Clone, Copy)]
enum Slot {
    Leaf(usize),
    Join(usize, usize),
}
impl Slot {
    fn replace(self, old: usize, new: usize) -> Self {
        let swap = |slot| if slot == old { new } else { slot };
        match self {
            Self::Join(left, right) => Self::Join(swap(left), swap(right)),
            Self::Leaf(_) => self,
        }
    }
}
/// Tree slots with their leaf sets as bit vectors; slot 0 is the root.
struct Search {
    nodes: Vec<NodeId>,
    adjacency: Vec<Vec<u64>>,
    children: Vec<Slot>,
    parents: Vec<usize>,
    sets: Vec<Vec<u64>>,
    ranks: Vec<usize>,
    work: usize,
}
fn has(set: &[u64], i: usize) -> bool {
    set[i / 64] >> (i % 64) & 1 == 1
}
impl Search {
    fn new(tree: &RankTree, graph: &Graph, work: usize) -> Result<Self> {
        let nodes: Vec<_> = graph.nodes().map(|(id, _)| id).collect();
        let index: BTreeMap<_, _> = nodes.iter().enumerate().map(|(i, &id)| (id, i)).collect();
        let words = nodes.len().div_ceil(64);
        let mut result = Self {
            adjacency: vec![vec![0; words]; nodes.len()],
            nodes,
            children: vec![],
            parents: vec![],
            sets: vec![],
            ranks: vec![],
            work,
        };
        result.charge(graph.edge_count())?;
        for (_, edge) in graph.edges() {
            let [a, b] = edge.endpoints.map(|id| index[&id]);
            if a != b {
                result.adjacency[a][b / 64] ^= 1 << (b % 64);
                result.adjacency[b][a / 64] ^= 1 << (a % 64);
            }
        }
        // Breadth-first slots, so that children follow their parents.
        let mut queue = std::collections::VecDeque::from([(tree, 0)]);
        let mut seen = vec![false; result.nodes.len()];
        let mut reserved = 1;
        while let Some((tree, parent)) = queue.pop_front() {
            result.charge(1)?;
            result.parents.push(parent);
            let slot = result.children.len();
            result.children.push(match tree {
                RankTree::Leaf(node) => {
                    let leaf = *index.get(node).ok_or(Error::UnknownNode)?;
                    if std::mem::replace(&mut seen[leaf], true) {
                        return Err(Error::InvalidCut);
                    }
                    Slot::Leaf(leaf)
                }
                RankTree::Join(left, right) => {
                    queue.extend([(&**left, slot), (&**right, slot)]);
                    reserved += 2;
                    Slot::Join(reserved - 2, reserved - 1)
                }
            });
        }
        if seen.contains(&false) {
            return Err(Error::InvalidCut);
        }
        let slots = result.children.len();
        result.sets = vec![vec![0; words]; slots];
        result.ranks = vec![0; slots];
        for slot in (0..slots).rev() {
            result.update(slot)?;
        }
        Ok(result)
    }
    fn charge(&mut self, cost: usize) -> Result<()> {
        self.work = self
            .work
            .checked_sub(cost)
            .ok_or(Error::RankLimit(Some("max_work")))?;
        Ok(())
    }
    /// Recompute one leaf set and cut rank from the children.
    fn update(&mut self, slot: usize) -> Result<()> {
        let mut set = vec![0; self.sets[slot].len()];
        match self.children[slot] {
            Slot::Leaf(leaf) => set[leaf / 64] |= 1 << (leaf % 64),
            Slot::Join(left, right) => {
                for (word, (a, b)) in set
                    .iter_mut()
                    .zip(self.sets[left].iter().zip(&self.sets[right]))
                {
                    *word = a | b;
                }
            }
        }
        let mut basis: Vec<(usize, Vec<u64>)> = vec![];
        let mut cost = 1;
        for (i, row) in self.adjacency.iter().enumerate() {
            if !has(&set, i) {
                continue;
            }
            let mut row: Vec<_> = row.iter().zip(&set).map(|(a, s)| a & !s).collect();
            cost += 1 + basis.len();
            for (lead, other) in &basis {
                if has(&row, *lead) {
                    for (word, x) in row.iter_mut().zip(other) {
                        *word ^= x;
                    }
                }
            }
            if let Some(k) = row.iter().position(|&word| word != 0) {
                basis.push((64 * k + row[k].trailing_zeros() as usize, row));
            }
        }
        self.sets[slot] = set;
        self.ranks[slot] = basis.len();
        self.charge(cost)
    }
    fn related(&self, a: usize, b: usize) -> bool {
        let contains = |x: &[u64], y: &[u64]| x.iter().zip(y).all(|(x, y)| y & !x == 0);
        let (x, y) = (&self.sets[a], &self.sets[b]);
        // Exchanging siblings changes no cut.
        contains(x, y) || contains(y, x) || self.parents[a] == self.parents[b]
    }
    fn exchange(&mut self, a: usize, b: usize) -> Result<()> {
        let (pa, pb) = (self.parents[a], self.parents[b]);
        for (parent, old, new) in [(pa, a, b), (pb, b, a)] {
            self.children[parent] = self.children[parent].replace(old, new);
            self.parents[new] = parent;
        }
        // Only ancestors change. Each path is updated from the bottom, and the second
        // pass also corrects the common part.
        for start in [pa, pb] {
            let mut slot = start;
            while slot != 0 {
                self.update(slot)?;
                slot = self.parents[slot];
            }
        }
        Ok(())
    }
    /// Width, then the sum of all cut ranks. The root has an empty cut.
    fn cost(&self) -> (usize, usize) {
        let width = self.ranks.iter().copied().max().unwrap_or(0);
        (width, self.ranks.iter().sum())
    }
    /// A smooth maximum: it rewards progress on every widest cut.
    fn energy(&self) -> f64 {
        let width = self.cost().0;
        let relative = |&rank: &usize| (rank as f64 - width as f64).exp2();
        let sum: f64 = self.ranks.iter().map(relative).sum();
        width as f64 + sum.log2()
    }
    fn tree(&self, slot: usize) -> RankTree {
        match self.children[slot] {
            Slot::Leaf(leaf) => RankTree::Leaf(self.nodes[leaf]),
            Slot::Join(left, right) => RankTree::join(self.tree(left), self.tree(right)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Slot;
    #[test]
    fn replacing_a_child_keeps_the_other_one_and_leaves() {
        assert!(matches!(Slot::Join(3, 4).replace(4, 7), Slot::Join(3, 7)));
        assert!(matches!(Slot::Leaf(4).replace(4, 7), Slot::Leaf(4)));
    }
}
