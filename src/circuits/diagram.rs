// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Atomic, bounded translation of gate operations into normalized ZX diagrams.
use crate::construction::{Patch, Wire};
use crate::error::within;
use crate::lowering::Lowering;
use crate::{
    EdgeId, EdgeKind, Error, EuclideanSpace, GlobalFactor, Graph, NodeId, NodeKind, Port,
    RationalAngle as A, RationalPhase as P, Result, SiteId,
    circuit::{Circuit, Gate},
    graph::{Edge, Node},
};
use std::collections::{BTreeMap, BTreeSet};
#[derive(Debug, Clone)]
#[non_exhaustive]
pub enum Operation {
    Gate(Gate),
    Cz(usize, usize),
    Swap(usize, usize),
    Y(usize),
    Rx {
        qubit: usize,
        angle: A,
    },
    Ry {
        qubit: usize,
        angle: A,
    },
    Rz {
        qubit: usize,
        angle: A,
    },
    U3 {
        qubit: usize,
        theta: A,
        phi: A,
        lambda: A,
    },
    Crx {
        control: usize,
        target: usize,
        angle: A,
    },
    Cry {
        control: usize,
        target: usize,
        angle: A,
    },
    Crz {
        control: usize,
        target: usize,
        angle: A,
    },
    ControlledU {
        control: usize,
        target: usize,
        theta: A,
        phi: A,
        lambda: A,
        gamma: A,
    },
    Rxx {
        a: usize,
        b: usize,
        angle: A,
    },
    Rzz {
        a: usize,
        b: usize,
        angle: A,
    },
    ControlledSwap {
        control: usize,
        a: usize,
        b: usize,
    },
    ControlledX {
        controls: Vec<usize>,
        target: usize,
    },
    ControlledPhase {
        controls: Vec<usize>,
        target: usize,
        angle: A,
    },
    PrepareZero(SiteId),
    ProjectZero(usize),
}
impl From<Gate> for Operation {
    fn from(value: Gate) -> Self {
        Self::Gate(value)
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DiagramLimits {
    pub max_vertices: usize,
}
impl Default for DiagramLimits {
    fn default() -> Self {
        Self {
            max_vertices: 2_000_000,
        }
    }
}
#[derive(Debug, Clone, PartialEq)]
pub struct Diagram {
    graph: Graph,
    factor: GlobalFactor,
    output_qubits: Vec<usize>,
}
impl Diagram {
    /// Unscaled tensor graph. It must always be used together with factor().
    pub fn unscaled_graph(&self) -> &Graph {
        &self.graph
    }
    /// Stored multiplier; retained phase terms are also part of the graph tensor.
    pub fn factor(&self) -> GlobalFactor {
        self.factor
    }
    pub fn output_qubits(&self) -> &[usize] {
        &self.output_qubits
    }
    pub fn into_parts(self) -> (Graph, GlobalFactor) {
        (self.graph, self.factor)
    }
    /// Compose a stored exact multiplier atomically, without expanding coefficients.
    pub fn multiply_factor(&mut self, factor: GlobalFactor) -> Result<()> {
        self.factor = self.factor.checked_mul(factor)?;
        Ok(())
    }
    /// Multiply the unscaled graph's exact coefficient without expanding factor().
    pub fn multiply_scalar(&mut self, value: crate::Cyclotomic8) -> Result<()> {
        self.graph.multiply_scalar(value)
    }
    /// Semantic Graph retaining normalization outside bounded Cyclotomic8 expansion.
    pub fn to_factored_graph(&self) -> Result<Graph> {
        let mut graph = self.graph.clone();
        graph.multiply_factor(self.factor)?;
        Ok(graph)
    }
    pub fn to_graph(&self) -> Result<Graph> {
        let mut graph = self.graph.clone();
        graph.multiply_scalar(self.factor.to_cyclotomic8()?)?;
        Ok(graph)
    }
    pub fn evaluate(&self, limits: crate::EvaluationLimits) -> Result<crate::Matrix> {
        crate::evaluate(&self.to_graph()?, limits)
    }
    pub fn evaluate_complex(
        &self,
        limits: crate::EvaluationLimits,
    ) -> Result<crate::numeric::ComplexMatrix> {
        let mut matrix = crate::numeric::evaluate_complex(&self.graph, limits)?;
        matrix.multiply(self.factor.to_complex()?)?;
        Ok(matrix)
    }
}
#[derive(Debug, Clone, PartialEq)]
pub struct DiagramBuilder {
    graph: Graph,
    wires: BTreeMap<usize, Wire>,
    next_qubit: usize,
    factor: GlobalFactor,
    limits: DiagramLimits,
}
impl DiagramBuilder {
    pub fn new(space: EuclideanSpace, sites: Vec<SiteId>, limits: DiagramLimits) -> Result<Self> {
        let limit = Error::ConstructionLimit;
        let vertices = sites.len().checked_mul(2);
        within(vertices, limits.max_vertices, "max_vertices", limit)?;
        let circuit = Circuit::new(space, sites)?;
        let next_qubit = circuit.sites().len();
        let mut wires = BTreeMap::new();
        for qubit in 0..next_qubit {
            wires.insert(qubit, circuit.wire(qubit)?);
        }
        Ok(Self {
            graph: circuit.into_graph(),
            wires,
            next_qubit,
            factor: GlobalFactor::ONE,
            limits,
        })
    }
    pub fn qubits(&self) -> usize {
        self.wires.len()
    }
    pub fn node_count(&self) -> usize {
        self.graph.node_count()
    }
    /// Stored multiplier; retained phase terms are also part of the graph tensor.
    pub fn factor(&self) -> GlobalFactor {
        self.factor
    }
    pub fn append(&mut self, operation: impl Into<Operation>) -> Result<()> {
        let mut planner = Planner::new(self, self.limits);
        planner.operation(&operation.into())?;
        let factor = planner.factor;
        let mut patch = planner.patch;
        self.next_qubit = patch.next_qubit;
        for qubit in &patch.removed {
            self.wires.remove(qubit);
        }
        for (qubit, wire) in std::mem::take(&mut patch.wires) {
            self.wires.insert(qubit, wire);
        }
        self.graph.commit_diagram_patch(patch);
        self.factor = factor;
        Ok(())
    }
    pub fn prepare_zero(&mut self, site: SiteId) -> Result<usize> {
        let index = self.next_qubit;
        self.append(Operation::PrepareZero(site))?;
        Ok(index)
    }
    pub fn project_zero(&mut self, qubit: usize) -> Result<()> {
        self.append(Operation::ProjectZero(qubit))
    }
    pub fn finish(mut self) -> Diagram {
        self.graph
            .finish_diagram_outputs(self.wires.values().map(|wire| wire.output).collect());
        Diagram {
            graph: self.graph,
            factor: self.factor,
            output_qubits: self.wires.keys().copied().collect(),
        }
    }
}
struct Planner<'a> {
    source: &'a DiagramBuilder,
    limits: DiagramLimits,
    base_vertices: usize,
    first_node: u64,
    first_edge: u64,
    patch: Patch,
    factor: GlobalFactor,
}
impl<'a> Planner<'a> {
    fn new(source: &'a DiagramBuilder, limits: DiagramLimits) -> Self {
        let (next_node, next_edge) = source.graph.allocation_cursor();
        Self {
            source,
            limits,
            base_vertices: source.graph.node_count(),
            first_node: next_node,
            first_edge: next_edge,
            factor: source.factor,
            patch: Patch {
                next_node,
                next_edge,
                nodes: vec![],
                edges: vec![],
                node_edits: BTreeMap::new(),
                edge_edits: BTreeMap::new(),
                wires: BTreeMap::new(),
                removed: BTreeSet::new(),
                next_qubit: source.next_qubit,
            },
        }
    }
    fn wire(&self, qubit: usize) -> Result<Wire> {
        if self.patch.removed.contains(&qubit) {
            return Err(Error::InvalidQubit);
        }
        self.patch
            .wires
            .get(&qubit)
            .or_else(|| self.source.wires.get(&qubit))
            .copied()
            .ok_or(Error::InvalidQubit)
    }

    fn node(&mut self, kind: NodeKind, site: SiteId, phase: Option<P>) -> Result<NodeId> {
        if self
            .base_vertices
            .checked_add(self.patch.nodes.len())
            .is_none_or(|n| n >= self.limits.max_vertices)
        {
            return Err(Error::ConstructionLimit(Some("max_vertices")));
        }
        let id = NodeId(self.patch.next_node);
        self.patch.next_node = self
            .patch
            .next_node
            .checked_add(1)
            .ok_or(Error::ArithmeticOverflow)?;
        self.patch.nodes.push((
            id,
            Node {
                kind,
                site,
                phase,
                layout: None,
            },
        ));
        Ok(id)
    }
    fn edge(&mut self, a: NodeId, b: NodeId, kind: EdgeKind) -> Result<EdgeId> {
        let id = EdgeId(self.patch.next_edge);
        self.patch.next_edge = self
            .patch
            .next_edge
            .checked_add(1)
            .ok_or(Error::ArithmeticOverflow)?;
        self.patch.edges.push((
            id,
            Edge {
                endpoints: [a, b],
                kind,
            },
        ));
        Ok(id)
    }
    fn edge_mut(&mut self, id: EdgeId) -> Result<&mut Edge> {
        if id.0 >= self.first_edge {
            return Ok(&mut self.patch.edges[(id.0 - self.first_edge) as usize].1);
        }
        Ok(match self.patch.edge_edits.entry(id) {
            std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(self.source.graph.edge(id)?.clone())
            }
        })
    }
    fn node_mut(&mut self, id: NodeId) -> Result<&mut Node> {
        if id.0 >= self.first_node {
            return Ok(&mut self.patch.nodes[(id.0 - self.first_node) as usize].1);
        }
        Ok(match self.patch.node_edits.entry(id) {
            std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(self.source.graph.node(id)?.clone())
            }
        })
    }
    fn insert_on_wire(
        &mut self,
        qubit: usize,
        kind: NodeKind,
        phase: Option<P>,
        site: SiteId,
    ) -> Result<NodeId> {
        let wire = self.wire(qubit)?;
        let node = self.node(kind, site, phase)?;
        self.edge_mut(wire.port.edge)?.endpoints[wire.port.end] = node;
        let edge = self.edge(node, wire.output, EdgeKind::Plain)?;
        self.patch.wires.insert(
            qubit,
            Wire {
                port: Port { edge, end: 1 },
                ..wire
            },
        );
        Ok(node)
    }
    fn gate(&mut self, gate: Gate) -> Result<()> {
        let plan = gate.plan_with(|q| Ok(self.wire(q)?.site))?;
        let mut nodes = vec![];
        for (qubit, kind, phase, site) in plan.nodes {
            nodes.push(self.insert_on_wire(qubit, kind, phase, site)?);
        }
        if plan.connect {
            self.edge(nodes[0], nodes[1], EdgeKind::Plain)?;
        }
        self.factor = self.factor.checked_mul(plan.factor)?;
        Ok(())
    }
    /// The normalized H self-loop selects b=1 through the adjacent H edge:
    /// sum_{a,b} (-1)^(a+a*b) exp(i*pi*phase*b)/2 = exp(i*pi*phase).
    /// No growing common denominator or compensating sqrt(2) power is needed.
    fn retain_phase(&mut self, site: SiteId, phase: P) -> Result<()> {
        let selector = self.node(NodeKind::ZSpider, site, Some(P::ZERO))?;
        let value = self.node(NodeKind::ZSpider, site, Some(phase))?;
        self.edge(selector, selector, EdgeKind::Hadamard)?;
        self.edge(selector, value, EdgeKind::Hadamard)?;
        Ok(())
    }
    fn phase_factor(&mut self, qubit: usize, angle: A) -> Result<()> {
        let phase = angle.phase()?;
        // Adding valid canonical phases can fail only on representation overflow.
        if let Ok(sum) = self.factor.phase.checked_add(phase) {
            self.factor.phase = sum;
            Ok(())
        } else {
            self.retain_phase(self.wire(qubit)?.site, phase)
        }
    }

    fn prepare(&mut self, site: SiteId) -> Result<usize> {
        self.source.graph.space().site(site)?;
        let spider = self.node(NodeKind::XSpider, site, Some(P::ZERO))?;
        let output = self.node(NodeKind::Boundary, site, None)?;
        let edge = self.edge(spider, output, EdgeKind::Plain)?;
        let wire = Wire {
            site,
            output,
            port: Port { edge, end: 1 },
        };
        let qubit = self.patch.next_qubit;
        self.patch.next_qubit = self
            .patch
            .next_qubit
            .checked_add(1)
            .ok_or(Error::ArithmeticOverflow)?;
        self.patch.wires.insert(qubit, wire);

        self.factor.sqrt2_power = self
            .factor
            .sqrt2_power
            .checked_sub(1)
            .ok_or(Error::ArithmeticOverflow)?;
        Ok(qubit)
    }
    fn project(&mut self, qubit: usize) -> Result<()> {
        let wire = self.wire(qubit)?;
        let node = self.node_mut(wire.output)?;
        node.kind = NodeKind::XSpider;
        node.phase = Some(P::ZERO);
        self.patch.wires.remove(&qubit);
        self.patch.removed.insert(qubit);
        self.factor.sqrt2_power = self
            .factor
            .sqrt2_power
            .checked_sub(1)
            .ok_or(Error::ArithmeticOverflow)?;
        Ok(())
    }
    fn controls(&self, controls: &[usize], target: usize) -> Result<SiteId> {
        let site = self.wire(target)?.site;
        let mut seen = BTreeSet::new();
        seen.insert(target);
        for &q in controls {
            let wire = self.wire(q)?;
            if !seen.insert(q) {
                return Err(Error::InvalidQubit);
            }
            if wire.site != site {
                return Err(Error::NonLocalEdge);
            }
        }
        Ok(site)
    }

    fn multi_x(&mut self, controls: &[usize], target: usize) -> Result<()> {
        let site = self.controls(controls, target)?;
        match controls {
            [] => self.x(target, A::new(1, 1)?),
            [c] => self.cx(*c, target),
            [a, b] => self.toffoli(*a, *b, target),
            _ => {
                let mut ancillas = vec![];
                for _ in 0..controls.len() - 2 {
                    ancillas.push(self.prepare(site)?);
                }
                self.toffoli(controls[0], controls[1], ancillas[0])?;
                for j in 2..controls.len() - 1 {
                    self.toffoli(ancillas[j - 2], controls[j], ancillas[j - 1])?;
                }
                self.toffoli(*ancillas.last().unwrap(), *controls.last().unwrap(), target)?;
                for j in (2..controls.len() - 1).rev() {
                    self.toffoli(ancillas[j - 2], controls[j], ancillas[j - 1])?;
                }
                self.toffoli(controls[0], controls[1], ancillas[0])?;
                for &q in ancillas.iter().rev() {
                    self.project(q)?;
                }
                Ok(())
            }
        }
    }
    fn multi_phase(&mut self, controls: &[usize], target: usize, angle: A) -> Result<()> {
        let site = self.controls(controls, target)?;
        match controls {
            [] => self.z(target, angle),
            [c] => self.controlled_phase(*c, target, angle),
            // H conjugates X to Z, which needs one ancilla fewer than the ladder below.
            _ if angle.phase()? == P::new(1, 1)? => {
                self.gate(Gate::H(target))?;
                self.multi_x(controls, target)?;
                self.gate(Gate::H(target))
            }
            _ => {
                let mut ancillas = vec![];
                for _ in 0..controls.len() - 1 {
                    ancillas.push(self.prepare(site)?);
                }
                self.toffoli(controls[0], controls[1], ancillas[0])?;
                for j in 2..controls.len() {
                    self.toffoli(ancillas[j - 2], controls[j], ancillas[j - 1])?;
                }
                self.controlled_phase(*ancillas.last().unwrap(), target, angle)?;
                for j in (2..controls.len()).rev() {
                    self.toffoli(ancillas[j - 2], controls[j], ancillas[j - 1])?;
                }
                self.toffoli(controls[0], controls[1], ancillas[0])?;
                for &q in ancillas.iter().rev() {
                    self.project(q)?;
                }
                Ok(())
            }
        }
    }
    fn operation(&mut self, operation: &Operation) -> Result<()> {
        match operation.clone() {
            Operation::Cz(a, b) => {
                let site = self.controls(&[a], b)?;
                let left = self.insert_on_wire(a, NodeKind::ZSpider, Some(P::ZERO), site)?;
                let right = self.insert_on_wire(b, NodeKind::ZSpider, Some(P::ZERO), site)?;
                self.edge(left, right, EdgeKind::Hadamard)?;
                // The normalized H edge contributes 1/sqrt(2).
                self.factor.sqrt2_power = self
                    .factor
                    .sqrt2_power
                    .checked_add(1)
                    .ok_or(Error::ArithmeticOverflow)?;
                Ok(())
            }
            Operation::Swap(a, b) => {
                self.controls(&[a], b)?;
                let left = self.wire(a)?;
                let right = self.wire(b)?;
                self.patch.wires.insert(a, right);
                self.patch.wires.insert(b, left);
                Ok(())
            }
            Operation::ControlledX { controls, target } => self.multi_x(&controls, target),
            Operation::ControlledPhase {
                controls,
                target,
                angle,
            } => self.multi_phase(&controls, target, angle),
            Operation::PrepareZero(site) => {
                self.prepare(site)?;
                Ok(())
            }
            Operation::ProjectZero(q) => self.project(q),
            _ => Lowering::operation(self, operation),
        }
    }
}

impl Lowering for Planner<'_> {
    fn gate(&mut self, gate: Gate) -> Result<()> {
        Planner::gate(self, gate)
    }
    fn phase_factor(&mut self, qubit: usize, angle: A) -> Result<()> {
        Planner::phase_factor(self, qubit, angle)
    }
    fn controls(&self, controls: &[usize], target: usize) -> Result<()> {
        Planner::controls(self, controls, target).map(|_| ())
    }
}

#[cfg(test)]
#[path = "../../tests/unit/diagram.rs"]
mod tests;
