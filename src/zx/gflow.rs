// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Focused XY generalized flow with a separately checked certificate.
use crate::open_graph::OpenGraph;
use crate::{Error, NodeId, Result, graphlike::GraphLike};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy)]
pub struct GFlowLimits {
    pub max_vertices: usize,
    pub max_work: usize,
}
impl Default for GFlowLimits {
    fn default() -> Self {
        Self {
            max_vertices: 256,
            max_work: 100_000_000,
        }
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GFlowCertificate {
    /// Outputs first (layer zero), then successively earlier measured layers.
    pub layers: Vec<Vec<NodeId>>,
    pub corrections: BTreeMap<NodeId, BTreeSet<NodeId>>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GFlowSearch {
    Found(GFlowCertificate),
    NoFlow { blocked: Vec<NodeId> },
}
fn xor_set(set: &mut BTreeSet<NodeId>, other: &BTreeSet<NodeId>) {
    for &id in other {
        if !set.insert(id) {
            set.remove(&id);
        }
    }
}
struct Work(usize);
impl Work {
    fn charge(&mut self, n: usize) -> Result<()> {
        self.0 = self
            .0
            .checked_sub(n)
            .ok_or(Error::GFlowLimit(Some("max_work")))?;
        Ok(())
    }
}
fn odd(open: &OpenGraph, set: &BTreeSet<NodeId>, work: &mut Work) -> Result<BTreeSet<NodeId>> {
    let mut odd = BTreeSet::new();
    for node in set {
        let index = *open.index.get(node).ok_or(Error::InvalidGFlow)?;
        work.charge(open.vertices.len())?;
        for (i, &edge) in open.adjacency[index].iter().enumerate() {
            if edge && !odd.insert(open.vertices[i]) {
                odd.remove(&open.vertices[i]);
            }
        }
    }
    Ok(odd)
}
/// Solve A*x=e_j for every unit right-hand side by one augmented elimination.
fn unit_solutions(
    open: &OpenGraph,
    rows: &[NodeId],
    columns: &[NodeId],
    work: &mut Work,
) -> Result<Vec<Option<BTreeSet<NodeId>>>> {
    let width = columns
        .len()
        .checked_add(rows.len())
        .ok_or(Error::GFlowLimit(None))?;
    let cells = rows.len().checked_mul(width);
    work.charge(cells.ok_or(Error::GFlowLimit(None))?)?;
    let mut matrix: Vec<Vec<bool>> = rows
        .iter()
        .enumerate()
        .map(|(r, id)| {
            let mut row: Vec<_> = columns.iter().map(|c| open.adjacent(*id, *c)).collect();
            row.extend((0..rows.len()).map(|j| j == r));
            row
        })
        .collect();
    let mut pivots = vec![];
    for column in 0..columns.len() {
        work.charge(rows.len())?;
        let rank = pivots.len();
        let Some(pivot) = (rank..rows.len()).find(|&r| matrix[r][column]) else {
            continue;
        };
        matrix.swap(rank, pivot);
        work.charge(width)?;
        let pivot_row = matrix[rank].clone();
        for (row, data) in matrix.iter_mut().enumerate() {
            if row != rank && data[column] {
                work.charge(width)?;
                for (bit, &pivot_bit) in data.iter_mut().zip(&pivot_row) {
                    *bit ^= pivot_bit;
                }
            }
        }
        pivots.push(column);
    }
    let mut result = vec![];
    for target in 0..rows.len() {
        work.charge(rows.len())?;
        if (pivots.len()..rows.len()).any(|row| matrix[row][columns.len() + target]) {
            result.push(None);
            continue;
        }
        let solution = pivots
            .iter()
            .enumerate()
            .filter(|&(r, _)| matrix[r][columns.len() + target])
            .map(|(_, &c)| columns[c])
            .collect();
        result.push(Some(solution));
    }
    Ok(result)
}
/// Find focused XY gflow. NoFlow is a structural result, distinct from a budget error.
pub fn find_gflow(graph: &GraphLike, limits: GFlowLimits) -> Result<GFlowSearch> {
    let mut work = Work(limits.max_work);
    let open = OpenGraph::new(graph, limits.max_vertices, &mut work.0, Error::GFlowLimit)?;
    let mut processed = open.outputs.clone();
    let mut remaining: BTreeSet<_> = open
        .vertices
        .iter()
        .copied()
        .filter(|id| !processed.contains(id))
        .collect();
    let mut layers = vec![processed.iter().copied().collect()];
    let mut corrections: BTreeMap<NodeId, BTreeSet<NodeId>> = BTreeMap::new();
    while !remaining.is_empty() {
        let rows: Vec<_> = remaining.iter().copied().collect();
        let columns: Vec<_> = processed.difference(&open.inputs).copied().collect();
        let solutions = unit_solutions(&open, &rows, &columns, &mut work)?;
        let mut layer = vec![];
        for (node, solution) in rows.into_iter().zip(solutions) {
            if let Some(mut correction) = solution {
                // Cancel odd support on already processed nonoutputs using
                // their previously focused corrections. Their measured odd
                // supports are singletons, so these cancellations commute.
                let odd = odd(&open, &correction, &mut work)?;
                for future in odd.difference(&open.outputs).filter(|&&id| id != node) {
                    let adjustment = corrections.get(future).ok_or(Error::InvalidGFlow)?;
                    work.charge(adjustment.len())?;
                    xor_set(&mut correction, adjustment);
                }
                corrections.insert(node, correction);
                layer.push(node);
            }
        }
        if layer.is_empty() {
            return Ok(GFlowSearch::NoFlow {
                blocked: remaining.into_iter().collect(),
            });
        }
        for &id in &layer {
            remaining.remove(&id);
            processed.insert(id);
        }
        layers.push(layer);
    }
    let certificate = GFlowCertificate {
        layers,
        corrections,
    };
    validate_gflow(graph, &certificate, limits)?;
    Ok(GFlowSearch::Found(certificate))
}
/// Independent direct-parity checker; does not rerun the elimination algorithm.
pub fn validate_gflow(
    graph: &GraphLike,
    certificate: &GFlowCertificate,
    limits: GFlowLimits,
) -> Result<()> {
    let mut work = Work(limits.max_work);
    let open = OpenGraph::new(graph, limits.max_vertices, &mut work.0, Error::GFlowLimit)?;
    if certificate.layers.len() > open.vertices.len() + 1
        || certificate.corrections.len() > open.vertices.len()
    {
        return Err(Error::InvalidGFlow);
    }
    let mut layer_of = BTreeMap::new();
    for (layer, nodes) in certificate.layers.iter().enumerate() {
        work.charge(nodes.len())?;
        if layer > 0 && nodes.is_empty() {
            return Err(Error::InvalidGFlow);
        }
        for &id in nodes {
            if layer_of.insert(id, layer).is_some() {
                return Err(Error::InvalidGFlow);
            }
        }
    }
    if layer_of.keys().copied().collect::<BTreeSet<_>>() != open.vertices.iter().copied().collect()
        || certificate
            .layers
            .first()
            .map(|v| v.iter().copied().collect::<BTreeSet<_>>())
            != Some(open.outputs.clone())
    {
        return Err(Error::InvalidGFlow);
    }
    let measured: BTreeSet<_> = open
        .vertices
        .iter()
        .copied()
        .filter(|id| !open.outputs.contains(id))
        .collect();
    if certificate
        .corrections
        .keys()
        .copied()
        .collect::<BTreeSet<_>>()
        != measured
    {
        return Err(Error::InvalidGFlow);
    }
    for &u in &measured {
        let correction = &certificate.corrections[&u];
        work.charge(correction.len())?;
        if correction.iter().any(|v| {
            open.inputs.contains(v) || layer_of.get(v).is_none_or(|&layer| layer >= layer_of[&u])
        }) {
            return Err(Error::InvalidGFlow);
        }
        let odd = odd(&open, correction, &mut work)?;
        if odd
            .intersection(&measured)
            .copied()
            .collect::<BTreeSet<_>>()
            != [u].into_iter().collect()
        {
            return Err(Error::InvalidGFlow);
        }
    }
    Ok(())
}

#[cfg(test)]
#[path = "../../tests/unit/gflow.rs"]
mod tests;
