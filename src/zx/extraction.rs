// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Bounded circuit extraction from graph-like diagrams, with explicit scalars and sites.
use crate::{
    Cyclotomic8 as C, Error, Graph, Result,
    circuit::Gate,
    graphlike::{GraphLike, verify},
    net::Net,
    program::ProgramLimits,
    rewrite::{SemanticVerification, Verification},
};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy)]
pub struct ExtractionOptions {
    pub max_vertices: usize,
    pub max_gates: usize,
    pub max_work: usize,
    pub verification: Verification,
}
impl Default for ExtractionOptions {
    fn default() -> Self {
        Self {
            max_vertices: 256,
            max_gates: 10000,
            max_work: 10_000_000,
            verification: Verification::default(),
        }
    }
}

/// Ordered gates and an explicit global multiplier; no scalar is discarded.
#[derive(Debug, Clone)]
pub struct ExtractedCircuit {
    gates: Vec<Gate>,
    scalar: C,
    factor: crate::GlobalFactor,
    space: crate::EuclideanSpace,
    sites: Vec<crate::SiteId>,
    pub semantics: SemanticVerification,
}
impl ExtractedCircuit {
    pub fn gates(&self) -> &[Gate] {
        &self.gates
    }
    pub fn scalar(&self) -> C {
        self.scalar
    }
    pub fn factor(&self) -> crate::GlobalFactor {
        self.factor
    }
    pub fn sites(&self) -> &[crate::SiteId] {
        &self.sites
    }
    /// Transfer an ordinary R^0 extracted circuit to gate IR, including scalar.
    /// A geometric placement must be forgotten explicitly before extraction.
    pub fn to_program(
        &self,
        limits: crate::program::ProgramLimits,
    ) -> Result<crate::program::Program> {
        if self.space.dimension() != 0 {
            return Err(Error::ExpectedOrdinaryZx);
        }
        let mut program =
            crate::program::Program::new(self.sites.len(), self.gates.clone(), limits)?;
        program.multiply_scalar(self.scalar)?;
        program.multiply_factor(self.factor)?;
        Ok(program)
    }
    /// Build compact circuit wiring, retaining exactly the extracted scalar.
    pub fn to_graph(&self) -> Result<Graph> {
        let mut circuit = crate::circuit::Circuit::new(self.space.clone(), self.sites.clone())?;
        for &gate in &self.gates {
            circuit.append(gate)?;
        }
        let mut g = circuit.into_graph();
        g.multiply_scalar(self.scalar)?;
        g.multiply_factor(self.factor)?;
        g.validate()?;
        Ok(g)
    }
}
/// Extract the circuit of a graph-like diagram, without simplifying it first. This is the
/// extraction of `simplify::extract_program` for a graph that keeps its site. A stalled
/// extraction is not evidence that the diagram is nonunitary or nonextractable.
pub fn extract(graph: &GraphLike, options: ExtractionOptions) -> Result<ExtractedCircuit> {
    let g = graph.graph();
    if g.inputs().len() != g.outputs().len() {
        return Err(Error::BoundaryTypeMismatch);
    }
    if g.node_count() > options.max_vertices {
        return Err(Error::ExtractionLimit(Some("max_vertices")));
    }
    let limits = ProgramLimits {
        max_qubits: usize::MAX,
        max_gates: options.max_gates,
    };
    let net = Net::new(g, BTreeMap::new(), options.max_work);
    let program = net.and_then(|net| net.extract(limits));
    let program = program.map_err(|error| match error {
        Error::GraphLikeLimit(limit) | Error::ProgramLimit(limit) => Error::ExtractionLimit(limit),
        other => other,
    })?;
    let mut result = ExtractedCircuit {
        gates: program.gates().to_vec(),
        scalar: program.scalar(),
        factor: program.factor(),
        space: g.space().clone(),
        sites: g
            .inputs()
            .iter()
            .map(|&id| g.node(id).unwrap().site)
            .collect(),
        semantics: SemanticVerification::NotRequested,
    };
    if let Verification::Exact(_) = options.verification {
        result.semantics = verify(g, &result.to_graph()?, options.verification)?;
    }
    Ok(result)
}

/// Extraction accompanied by a separately validated focused-XY-flow witness.
#[derive(Debug, Clone)]
pub struct CertifiedExtraction {
    pub circuit: ExtractedCircuit,
    pub flow: crate::gflow::GFlowCertificate,
}
pub fn extract_certified(
    graph: &GraphLike,
    options: ExtractionOptions,
    limits: crate::gflow::GFlowLimits,
) -> Result<CertifiedExtraction> {
    if graph.graph().inputs().len() != graph.graph().outputs().len() {
        return Err(Error::BoundaryTypeMismatch);
    }
    let crate::gflow::GFlowSearch::Found(flow) = crate::gflow::find_gflow(graph, limits)? else {
        return Err(Error::NoGFlow);
    };
    let circuit = extract(graph, options)?;
    Ok(CertifiedExtraction { circuit, flow })
}

#[cfg(test)]
#[path = "../../tests/unit/extraction.rs"]
mod tests;
