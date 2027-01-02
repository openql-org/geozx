// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

use super::model::*;
use crate::{
    Error, GlobalFactor, NodeId, RationalPhase as P, Result,
    graphlike::{GraphLike, verify},
    open_graph::OpenGraph,
    pauli::{Pauli, PauliRow},
    pauli_flow::{PauliFlowCertificate, PauliFlowSearch, find_pauli_flow, xy_measurements},
    rewrite::{SemanticVerification, Verification},
};
use std::collections::{BTreeMap, BTreeSet};
struct Work(usize);
impl Work {
    fn charge(&mut self, n: usize) -> Result<()> {
        self.0 = self
            .0
            .checked_sub(n)
            .ok_or(Error::ExtractionLimit(Some("max_work")))?;
        Ok(())
    }
}
fn step(
    graph: &GraphLike,
    open: &OpenGraph,
    flow: &PauliFlowCertificate,
    node: NodeId,
    past: &BTreeSet<NodeId>,
    resources: &BTreeMap<NodeId, usize>,
    work: &mut Work,
) -> Result<MeasurementStep> {
    let set = &flow.corrections[&node];
    work.charge(
        open.vertices
            .len()
            .checked_mul(6)
            .and_then(|n| n.checked_mul(set.len() + 1))
            .ok_or(Error::ExtractionLimit(None))?,
    )?;
    let mut product = PauliRow::identity(open.vertices.len());
    for vertex in set {
        let i = open.index[vertex];
        let mut generator = PauliRow::identity(open.vertices.len());
        generator.x[i] = true;
        generator.z.clone_from(&open.adjacency[i]);
        product.multiply(&generator);
    }
    let signed = product.signed();
    let mut negative = signed.negative;
    for vertex in past {
        let phase = graph.graph().node(*vertex)?.phase.unwrap();
        match signed.axes[open.index[vertex]] {
            Pauli::I => {}
            Pauli::X if phase.denominator() == 1 => negative ^= phase.numerator() == 1,
            Pauli::Y if phase.denominator() == 2 => negative ^= phase.numerator() == 1,
            _ => return Err(Error::InvalidPauliFlow),
        }
    }
    let phase = graph.graph().node(node)?.phase.unwrap();
    let local = match signed.axes[open.index[&node]] {
        Pauli::Z => P::ZERO,
        Pauli::X => phase.checked_add(P::new(1, 1)?)?,
        Pauli::Y => phase.checked_add(P::new(3, 2)?)?,
        Pauli::I => return Err(Error::InvalidPauliFlow),
    };
    let phase_correction = local
        .checked_add(P::new(i128::from(negative), 1)?)?
        .negated();
    let corrections = open
        .vertices
        .iter()
        .enumerate()
        .filter(|(_, id)| **id != node && !past.contains(id))
        .filter_map(|(i, id)| {
            let axis = signed.axes[i];
            (axis != Pauli::I).then_some(ConditionalPauli {
                qubit: resources[id],
                axis,
            })
        })
        .collect();
    Ok(MeasurementStep {
        vertex: node,
        qubit: resources[&node],
        angle: phase.negated(),
        corrections,
        phase_correction,
    })
}
/// Extract a branch-exact pattern for ordinary ZX XY phases and their X/Y axes.
pub fn extract_measurement_pattern(
    graph: &GraphLike,
    options: PatternOptions,
) -> Result<MeasurementPattern> {
    let mut work = Work(options.max_work);
    let open = OpenGraph::new(
        graph,
        options.flow.max_vertices,
        &mut work.0,
        Error::ExtractionLimit,
    )?;
    let labels = xy_measurements(graph, options.flow)?;
    let PauliFlowSearch::Found(flow) = find_pauli_flow(graph, &labels, options.flow)? else {
        return Err(Error::NoPauliFlow);
    };
    let mut resources: BTreeMap<_, _> = open
        .input_order
        .iter()
        .enumerate()
        .map(|(i, &id)| (id, i))
        .collect();
    let mut commands = vec![];
    for &node in &open.vertices {
        if !open.inputs.contains(&node) {
            let q = resources.len();
            resources.insert(node, q);
            commands.push(PatternCommand::PreparePlus {
                qubit: q,
                site: graph.graph().node(node)?.site,
            });
        }
    }
    let mut edge_count = 0;
    for a in 0..open.vertices.len() {
        for b in a + 1..open.vertices.len() {
            work.charge(1)?;
            if open.adjacency[a][b] {
                commands.push(PatternCommand::Cz {
                    a: resources[&open.vertices[a]],
                    b: resources[&open.vertices[b]],
                });
                edge_count += 1;
            }
        }
    }
    let mut measurements = vec![];
    let mut past = BTreeSet::new();
    for layer in flow.layers.iter().skip(1).rev() {
        for &node in layer {
            measurements.push(step(
                graph, &open, &flow, node, &past, &resources, &mut work,
            )?);
            commands.push(PatternCommand::Measure {
                step: measurements.len() - 1,
            });
            past.insert(node);
        }
    }
    for &node in &open.output_order {
        let phase = graph.graph().node(node)?.phase.unwrap();
        if phase != P::ZERO {
            commands.push(PatternCommand::ZPhase {
                qubit: resources[&node],
                phase,
            });
        }
    }
    // Final live wire order follows resource IDs; explicitly permute to source outputs.
    let mut current: Vec<_> = open.output_order.to_vec();
    current.sort_by_key(|id| resources[id]);
    let slots: Vec<_> = current.iter().map(|id| resources[id]).collect();
    for (i, &node) in open.output_order.iter().enumerate() {
        work.charge(current.len())?;
        let j = current.iter().position(|&id| id == node).unwrap();
        if i != j {
            commands.push(PatternCommand::Swap {
                a: slots[i],
                b: slots[j],
            });
            current.swap(i, j);
        }
    }
    work.charge(commands.len())?;
    let mut input_sites = vec![];
    for id in &open.input_order {
        input_sites.push(graph.graph().node(*id)?.site);
    }
    let power = 2 * open.vertices.len() as i128
        - open.inputs.len() as i128
        - open.outputs.len() as i128
        - edge_count as i128;
    let mut pattern = MeasurementPattern {
        space: graph.graph().space().clone(),
        input_sites,
        inputs: open.input_order,
        outputs: open.output_order,
        resources,
        commands,
        measurements,
        flow,
        factor: GlobalFactor {
            sqrt2_power: power,
            phase: P::ZERO,
        }
        .checked_mul(graph.graph().factor())?,
        scalar: graph.graph().scalar(),
        max_operations: options.max_operations,
        semantics: SemanticVerification::NotRequested,
    };
    let diagram = pattern.to_diagram(options.diagram_limits)?;
    pattern.semantics = match options.verification {
        Verification::NotRequested => SemanticVerification::NotRequested,
        Verification::Exact(_) => {
            verify(graph.graph(), &diagram.to_graph()?, options.verification)?
        }
    };
    Ok(pattern)
}

#[cfg(test)]
#[path = "../../../tests/unit/measurement_pattern.rs"]
mod tests;
