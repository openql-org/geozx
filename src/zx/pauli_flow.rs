// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Bounded Pauli flow for explicitly labelled open graphs, with independent validation.
use crate::open_graph::OpenGraph as Open;
use crate::{Error, NodeId, RationalPhase, Result, graphlike::GraphLike};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Measurement {
    Xy,
    Xz,
    Yz,
    X,
    Y,
    Z,
}
impl Measurement {
    /// Classify an XY-plane angle; no inference of other measurement planes.
    pub fn from_xy_phase(phase: RationalPhase) -> Self {
        match phase.denominator() {
            1 => Self::X,
            2 => Self::Y,
            _ => Self::Xy,
        }
    }
}
#[derive(Debug, Clone, Copy)]
pub struct PauliFlowLimits {
    pub max_vertices: usize,
    pub max_work: usize,
}
impl Default for PauliFlowLimits {
    fn default() -> Self {
        Self {
            max_vertices: 128,
            max_work: 100_000_000,
        }
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PauliFlowCertificate {
    /// Outputs in layer zero; earlier measurements have larger layer indices.
    pub layers: Vec<Vec<NodeId>>,
    pub corrections: BTreeMap<NodeId, BTreeSet<NodeId>>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PauliFlowSearch {
    Found(PauliFlowCertificate),
    NoFlow { blocked: Vec<NodeId> },
}
struct Work(usize);
impl Work {
    fn charge(&mut self, amount: usize) -> Result<()> {
        self.0 = self
            .0
            .checked_sub(amount)
            .ok_or(Error::PauliFlowLimit(Some("max_work")))?;
        Ok(())
    }
}
fn validate_labels(open: &Open, labels: &BTreeMap<NodeId, Measurement>) -> Result<()> {
    if labels.len() != open.vertices.len() - open.outputs.len()
        || labels
            .keys()
            .any(|id| !open.index.contains_key(id) || open.outputs.contains(id))
        || open
            .inputs
            .iter()
            .filter(|i| !open.outputs.contains(i))
            .any(|i| !matches!(labels[i], Measurement::Xy | Measurement::X | Measurement::Y))
    {
        return Err(Error::InvalidMeasurementLabels);
    }
    Ok(())
}
/// Treat integer/half-integer XY phases as X/Y, and all other phases as XY.
/// Measurement labels are structural annotations, not inferred measurement channels.
pub fn xy_measurements(
    graph: &GraphLike,
    limits: PauliFlowLimits,
) -> Result<BTreeMap<NodeId, Measurement>> {
    let mut remaining = limits.max_work;
    let open = Open::new(
        graph,
        limits.max_vertices,
        &mut remaining,
        Error::PauliFlowLimit,
    )?;
    let mut labels = BTreeMap::new();
    for &id in &open.vertices {
        if !open.outputs.contains(&id) {
            labels.insert(
                id,
                Measurement::from_xy_phase(graph.graph().node(id)?.phase.unwrap()),
            );
        }
    }
    Ok(labels)
}
/// Solve an augmented binary system. Free variables are zero; None means inconsistent.
fn solve(mut matrix: Vec<Vec<bool>>, columns: usize, work: &mut Work) -> Result<Option<Vec<bool>>> {
    let mut pivots = vec![];
    for col in 0..columns {
        work.charge(matrix.len())?;
        let rank = pivots.len();
        let Some(pivot) = (rank..matrix.len()).find(|&row| matrix[row][col]) else {
            continue;
        };
        matrix.swap(rank, pivot);
        work.charge(columns + 1)?;
        let pivot_row = matrix[rank].clone();
        for (r, row) in matrix.iter_mut().enumerate() {
            if r != rank && row[col] {
                work.charge(columns + 1)?;
                for (bit, &other) in row.iter_mut().zip(&pivot_row) {
                    *bit ^= other;
                }
            }
        }
        pivots.push(col);
    }
    work.charge(matrix.len())?;
    if (pivots.len()..matrix.len()).any(|r| matrix[r][columns]) {
        return Ok(None);
    }
    let mut result = vec![false; columns];
    for (r, &col) in pivots.iter().enumerate() {
        result[col] = matrix[r][columns];
    }
    Ok(Some(result))
}
fn correction(
    open: &Open,
    labels: &BTreeMap<NodeId, Measurement>,
    remaining: &BTreeSet<usize>,
    u: usize,
    work: &mut Work,
) -> Result<Option<BTreeSet<NodeId>>> {
    let columns: Vec<_> = (0..open.vertices.len())
        .filter(|i| !open.inputs.contains(&open.vertices[*i]))
        .collect();
    // At most two equations per remaining vertex, including the target's local conditions.
    work.charge(
        remaining
            .len()
            .checked_mul(2)
            .and_then(|r| r.checked_mul(columns.len() + 1))
            .ok_or(Error::PauliFlowLimit(None))?,
    )?;
    let mut matrix = vec![];
    for &v in remaining {
        let mut x: Vec<_> = columns.iter().map(|&i| i == v).collect();
        let mut z: Vec<_> = columns.iter().map(|&i| open.adjacency[v][i]).collect();
        x.push(false);
        z.push(false);
        let label = labels[&open.vertices[v]];
        if v == u {
            match label {
                Measurement::Xy => {
                    z[columns.len()] = true;
                    matrix.extend([x, z]);
                }
                Measurement::Xz => {
                    x[columns.len()] = true;
                    z[columns.len()] = true;
                    matrix.extend([x, z]);
                }
                Measurement::Yz => {
                    x[columns.len()] = true;
                    matrix.extend([x, z]);
                }
                Measurement::X => {
                    z[columns.len()] = true;
                    matrix.push(z);
                }
                Measurement::Z => {
                    x[columns.len()] = true;
                    matrix.push(x);
                }
                Measurement::Y => {
                    for (a, b) in x.iter_mut().zip(z) {
                        *a ^= b;
                    }
                    x[columns.len()] = true;
                    matrix.push(x);
                }
            }
        } else {
            match label {
                Measurement::X => matrix.push(z),
                Measurement::Z => matrix.push(x),
                Measurement::Y => {
                    for (a, b) in x.iter_mut().zip(z) {
                        *a ^= b;
                    }
                    matrix.push(x);
                }
                _ => matrix.extend([x, z]),
            }
        }
    }
    Ok(solve(matrix, columns.len(), work)?.map(|solution| {
        columns
            .iter()
            .zip(solution)
            .filter_map(|(&i, bit)| bit.then_some(open.vertices[i]))
            .collect()
    }))
}
/// Backward-layer search derived directly from the nine Pauli-flow conditions.
pub fn find_pauli_flow(
    graph: &GraphLike,
    labels: &BTreeMap<NodeId, Measurement>,
    limits: PauliFlowLimits,
) -> Result<PauliFlowSearch> {
    let mut work = Work(limits.max_work);
    let open = Open::new(
        graph,
        limits.max_vertices,
        &mut work.0,
        Error::PauliFlowLimit,
    )?;
    validate_labels(&open, labels)?;
    let mut remaining: BTreeSet<_> = (0..open.vertices.len())
        .filter(|i| !open.outputs.contains(&open.vertices[*i]))
        .collect();
    let mut layers = vec![open.outputs.iter().copied().collect()];
    let mut corrections = BTreeMap::new();
    while !remaining.is_empty() {
        let mut layer = vec![];
        for &u in &remaining {
            if let Some(set) = correction(&open, labels, &remaining, u, &mut work)? {
                layer.push(open.vertices[u]);
                corrections.insert(open.vertices[u], set);
            }
        }
        if layer.is_empty() {
            return Ok(PauliFlowSearch::NoFlow {
                blocked: remaining.iter().map(|&i| open.vertices[i]).collect(),
            });
        }
        for id in &layer {
            remaining.remove(&open.index[id]);
        }
        layers.push(layer);
    }
    let certificate = PauliFlowCertificate {
        layers,
        corrections,
    };
    validate_pauli_flow(graph, labels, &certificate, limits)?;
    Ok(PauliFlowSearch::Found(certificate))
}
/// Direct neighborhood/order checker, independent of the linear-system construction.
pub fn validate_pauli_flow(
    graph: &GraphLike,
    labels: &BTreeMap<NodeId, Measurement>,
    certificate: &PauliFlowCertificate,
    limits: PauliFlowLimits,
) -> Result<()> {
    let mut work = Work(limits.max_work);
    let open = Open::new(
        graph,
        limits.max_vertices,
        &mut work.0,
        Error::PauliFlowLimit,
    )?;
    validate_labels(&open, labels)?;
    if certificate.layers.len() > open.vertices.len() + 1
        || certificate.corrections.len() != labels.len()
    {
        return Err(Error::InvalidPauliFlow);
    }
    let mut layer_of = BTreeMap::new();
    for (layer, nodes) in certificate.layers.iter().enumerate() {
        work.charge(nodes.len())?;
        if layer > 0 && nodes.is_empty() {
            return Err(Error::InvalidPauliFlow);
        }
        for &id in nodes {
            if layer_of.insert(id, layer).is_some() {
                return Err(Error::InvalidPauliFlow);
            }
        }
    }
    if layer_of.keys().copied().collect::<BTreeSet<_>>() != open.vertices.iter().copied().collect()
        || certificate
            .layers
            .first()
            .map(|nodes| nodes.iter().copied().collect::<BTreeSet<_>>())
            != Some(open.outputs.iter().copied().collect())
        || certificate.corrections.keys().ne(labels.keys())
    {
        return Err(Error::InvalidPauliFlow);
    }
    for (&id, &label) in labels {
        let u = open.index[&id];
        let set = &certificate.corrections[&id];
        work.charge(set.len())?;
        if set
            .iter()
            .any(|v| !open.index.contains_key(v) || open.inputs.contains(v))
        {
            return Err(Error::InvalidPauliFlow);
        }
        work.charge(
            open.vertices
                .len()
                .checked_mul(set.len() + 1)
                .ok_or(Error::PauliFlowLimit(None))?,
        )?;
        let x = set.contains(&id);
        let z = set
            .iter()
            .filter(|v| open.adjacency[u][open.index[v]])
            .count()
            % 2
            == 1;
        let local = match label {
            Measurement::Xy => !x && z,
            Measurement::Xz => x && z,
            Measurement::Yz => x && !z,
            Measurement::X => z,
            Measurement::Y => x != z,
            Measurement::Z => x,
        };
        if !local {
            return Err(Error::InvalidPauliFlow);
        }
        for (v, &other) in open.vertices.iter().enumerate() {
            if other == id || layer_of[&other] < layer_of[&id] {
                continue;
            }
            let other_label = labels[&other];
            let x = set.contains(&other);
            let z = set
                .iter()
                .filter(|n| open.adjacency[v][open.index[n]])
                .count()
                % 2
                == 1;
            if (x && !matches!(other_label, Measurement::X | Measurement::Y))
                || (z && !matches!(other_label, Measurement::Y | Measurement::Z))
                || (other_label == Measurement::Y && x != z)
            {
                return Err(Error::InvalidPauliFlow);
            }
        }
    }
    Ok(())
}
