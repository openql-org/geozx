// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Explicit hub realization of ordinary graph algorithms with fixed geometric interfaces.
use crate::{
    EuclideanSpace, Graph, Result, SiteId,
    extraction::{ExtractedCircuit, ExtractionOptions},
    graphlike::{GraphLike, GraphLikeLimits, GraphLikeReductionReport},
    rewrite::{SemanticVerification, Verification},
};
#[derive(Debug, Clone)]
pub struct LocatedGraphLike {
    logical: GraphLike,
    space: EuclideanSpace,
    hub: SiteId,
    inputs: Vec<SiteId>,
    outputs: Vec<SiteId>,
    pub semantics: SemanticVerification,
}
fn realize(
    graph: &Graph,
    space: &EuclideanSpace,
    hub: SiteId,
    inputs: &[SiteId],
    outputs: &[SiteId],
) -> Result<Graph> {
    let mut placed = graph.embed_at(space.clone(), hub)?;
    placed.place_interfaces(inputs, outputs)?;
    placed.validate()?;
    Ok(placed)
}
/// Explicitly choose a new implementation at hub; transport costs may increase.
/// Source geometry is retained for ordered interfaces, not silently equated with layout.
pub fn normalize_at(
    graph: &Graph,
    hub: SiteId,
    limits: GraphLikeLimits,
    verification: Verification,
) -> Result<LocatedGraphLike> {
    graph.validate()?;
    graph.space().site(hub)?;
    let mut inputs = vec![];
    for &id in graph.inputs() {
        inputs.push(graph.node(id)?.site);
    }
    let mut outputs = vec![];
    for &id in graph.outputs() {
        outputs.push(graph.node(id)?.site);
    }
    let ordinary = graph.forget_geometry()?;
    let logical = crate::graphlike::normalize(&ordinary, limits, Verification::NotRequested)?;
    let mut result = LocatedGraphLike {
        logical,
        space: graph.space().clone(),
        hub,
        inputs,
        outputs,
        semantics: SemanticVerification::NotRequested,
    };
    result.semantics = crate::graphlike::verify(graph, &result.to_graph()?, verification)?;
    Ok(result)
}
impl LocatedGraphLike {
    /// Explicit ordinary semantic view; its sites are not physical placements.
    pub fn logical(&self) -> &GraphLike {
        &self.logical
    }
    pub fn to_graph(&self) -> Result<Graph> {
        realize(
            self.logical.graph(),
            &self.space,
            self.hub,
            &self.inputs,
            &self.outputs,
        )
    }
    pub fn reduce(
        &mut self,
        max_steps: usize,
        verification: Verification,
    ) -> Result<GraphLikeReductionReport> {
        let report = self.logical.reduce(max_steps, verification)?;
        if report
            .steps
            .iter()
            .any(|s| s.semantics == SemanticVerification::NotRequested)
        {
            self.semantics = SemanticVerification::NotRequested;
        }
        Ok(report)
    }
    pub fn find_gflow(
        &self,
        limits: crate::gflow::GFlowLimits,
    ) -> Result<crate::gflow::GFlowSearch> {
        crate::gflow::find_gflow(&self.logical, limits)
    }
    pub fn find_pauli_flow(
        &self,
        measurements: &std::collections::BTreeMap<crate::NodeId, crate::pauli_flow::Measurement>,
        limits: crate::pauli_flow::PauliFlowLimits,
    ) -> Result<crate::pauli_flow::PauliFlowSearch> {
        crate::pauli_flow::find_pauli_flow(&self.logical, measurements, limits)
    }
    pub fn extract(&self, options: ExtractionOptions) -> Result<LocatedCircuit> {
        let circuit = crate::extraction::extract(&self.logical, options)?;
        Ok(LocatedCircuit {
            circuit,
            space: self.space.clone(),
            hub: self.hub,
            inputs: self.inputs.clone(),
            outputs: self.outputs.clone(),
        })
    }
}
#[derive(Debug, Clone)]
pub struct LocatedCircuit {
    circuit: ExtractedCircuit,
    space: EuclideanSpace,
    hub: SiteId,
    inputs: Vec<SiteId>,
    outputs: Vec<SiteId>,
}
impl LocatedCircuit {
    pub fn logical(&self) -> &ExtractedCircuit {
        &self.circuit
    }
    pub fn to_graph(&self) -> Result<Graph> {
        realize(
            &self.circuit.to_graph()?,
            &self.space,
            self.hub,
            &self.inputs,
            &self.outputs,
        )
    }
}
