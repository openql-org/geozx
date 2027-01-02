// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Ordered qubit circuits with explicit sites and exact gate normalization.
use crate::construction::GatePlan;
use crate::{
    EdgeKind, Error, EuclideanSpace, GlobalFactor, Graph, NodeKind, Port, RationalPhase, Result,
    SiteId,
};

/// Phase gates use diag(1, exp(i*pi*phase)), conjugated by H for XPhase.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Gate {
    H(usize),
    ZPhase { qubit: usize, phase: RationalPhase },
    XPhase { qubit: usize, phase: RationalPhase },
    Cnot { control: usize, target: usize },
}

impl Gate {
    /// Hermitian adjoint, retaining the exact phase-gate convention.
    pub fn adjoint(self) -> Self {
        match self {
            Self::ZPhase { qubit, phase } => Self::ZPhase {
                qubit,
                phase: phase.negated(),
            },
            Self::XPhase { qubit, phase } => Self::XPhase {
                qubit,
                phase: phase.negated(),
            },
            _ => self,
        }
    }
    pub(crate) fn shifted(self, offset: usize) -> Result<Self> {
        let q = |index: usize| index.checked_add(offset).ok_or(Error::ProgramLimit(None));
        Ok(match self {
            Self::H(index) => Self::H(q(index)?),
            Self::ZPhase { qubit, phase } => Self::ZPhase {
                qubit: q(qubit)?,
                phase,
            },
            Self::XPhase { qubit, phase } => Self::XPhase {
                qubit: q(qubit)?,
                phase,
            },
            Self::Cnot { control, target } => Self::Cnot {
                control: q(control)?,
                target: q(target)?,
            },
        })
    }
    pub(crate) fn plan(self, sites: &[SiteId]) -> Result<GatePlan> {
        self.plan_with(|qubit| sites.get(qubit).copied().ok_or(Error::InvalidQubit))
    }
    pub(crate) fn plan_with(
        self,
        mut site_at: impl FnMut(usize) -> Result<SiteId>,
    ) -> Result<GatePlan> {
        let mut nodes = vec![];
        let mut connect = false;
        let mut factor = GlobalFactor::ONE;
        match self {
            Self::H(qubit) | Self::ZPhase { qubit, .. } | Self::XPhase { qubit, .. } => {
                let site = site_at(qubit)?;
                let (kind, phase) = match self {
                    Self::ZPhase { phase, .. } => (NodeKind::ZSpider, Some(phase)),
                    Self::XPhase { phase, .. } => (NodeKind::XSpider, Some(phase)),
                    _ => (NodeKind::Hadamard, None),
                };
                nodes.push((qubit, kind, phase, site));
            }
            Self::Cnot { control, target } => {
                let c = site_at(control)?;
                let t = site_at(target)?;
                if control == target {
                    return Err(Error::InvalidQubit);
                }
                if c != t {
                    return Err(Error::NonLocalEdge);
                }
                nodes.push((control, NodeKind::ZSpider, Some(RationalPhase::ZERO), c));
                nodes.push((target, NodeKind::XSpider, Some(RationalPhase::ZERO), t));
                connect = true;
                factor.sqrt2_power = 1;
            }
        }
        Ok(GatePlan {
            nodes,
            connect,
            factor,
        })
    }
}

/// Gates are appended in application order; qubit zero is the most significant bit.
#[derive(Debug, Clone, PartialEq)]
pub struct Circuit {
    graph: Graph,
    sites: Vec<SiteId>,
    output_ports: Vec<Port>,
}
impl Circuit {
    /// Construct identity wires at the supplied sites, including the empty circuit.
    pub fn new(space: EuclideanSpace, sites: Vec<SiteId>) -> Result<Self> {
        let mut graph = Graph::new(space);
        let mut inputs = Vec::with_capacity(sites.len());
        let mut outputs = Vec::with_capacity(sites.len());
        let mut output_ports = Vec::with_capacity(sites.len());
        for &site in &sites {
            let i = graph.add_node(NodeKind::Boundary, site, None)?;
            let o = graph.add_node(NodeKind::Boundary, site, None)?;
            let edge = graph.add_edge(i, o, EdgeKind::Plain)?;
            output_ports.push(Port { edge, end: 1 });
            inputs.push(i);
            outputs.push(o);
        }
        graph.set_boundaries(inputs, outputs)?;
        Ok(Self {
            graph,
            sites,
            output_ports,
        })
    }
    pub fn graph(&self) -> &Graph {
        &self.graph
    }
    /// Current output sites, in qubit order; input sites remain fixed.
    pub fn sites(&self) -> &[SiteId] {
        &self.sites
    }
    /// Append one explicit transport, even for identical or coincident sites.
    /// Changes the selected output site without moving any other qubit.
    pub fn move_qubit(&mut self, qubit: usize, destination: SiteId) -> Result<()> {
        self.sites.get(qubit).ok_or(Error::InvalidQubit)?;
        self.graph.space().site(destination)?;
        let port = self.graph.transport_output(qubit, destination)?;
        self.output_ports[qubit] = port;
        self.sites[qubit] = destination;
        Ok(())
    }
    pub(crate) fn wire(&self, qubit: usize) -> Result<crate::construction::Wire> {
        let site = *self.sites.get(qubit).ok_or(Error::InvalidQubit)?;
        Ok(crate::construction::Wire {
            site,
            output: self.graph.outputs()[qubit],
            port: self.output_ports[qubit],
        })
    }
    pub fn into_graph(self) -> Graph {
        self.graph
    }
    /// Append atomically. CNOT requires two distinct qubits at the same site.
    /// Move qubits explicitly to a common site before applying a nonlocal gate.
    pub fn append(&mut self, gate: Gate) -> Result<()> {
        let plan = gate.plan(&self.sites)?;
        self.graph.append_gate(&plan, &mut self.output_ports)
    }
}
