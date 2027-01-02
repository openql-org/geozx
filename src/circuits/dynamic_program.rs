// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Programs with measurement, reset, and classically controlled gates.
//! See `docs/specifications/classical-control.md`.
use crate::error::within;
use crate::{
    EdgeKind, Error, EuclideanSpace, GlobalFactor, Graph, NodeId, NodeKind, RationalPhase as P,
    Result, SiteId,
    boolean_diagram::{BooleanDiagram, BooleanFunction, BooleanPhase},
    circuit::Gate,
    diagram::Operation,
    program::{Program, ProgramLimits},
};

/// A step runs only if a classical register has this value; bit 0 is the least significant.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Condition {
    pub register: usize,
    pub value: u64,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Action {
    Gate(Gate),
    /// Multiplication by exp(i pi phase).
    GlobalPhase(P),
    /// Measure in the computational basis. Classical bits are numbered through all registers.
    Measure {
        qubit: usize,
        bit: usize,
    },
    /// Measure without a record, then restore the zero state.
    Reset(usize),
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Step {
    pub condition: Option<Condition>,
    pub action: Action,
}
/// Steps on qubits and classical registers. Every measurement and reset, in order, has one
/// Boolean variable for its outcome; the program is one linear map for each outcome.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DynamicProgram {
    qubits: usize,
    registers: Vec<usize>,
    steps: Vec<Step>,
    limits: ProgramLimits,
}
impl DynamicProgram {
    /// Registers need a positive length. All classical bits start as zero. `max_qubits` also bounds the number of classical
    /// bits, and `max_gates` the number of steps.
    pub fn new(qubits: usize, registers: Vec<usize>, limits: ProgramLimits) -> Result<Self> {
        let bits = registers
            .iter()
            .try_fold(0usize, |sum, &n| sum.checked_add(n));
        for amount in [Some(qubits), bits] {
            within(amount, limits.max_qubits, "max_qubits", Error::ProgramLimit)?;
        }
        if registers.contains(&0) {
            return Err(Error::InvalidClassicalBit);
        }
        Ok(Self {
            qubits,
            registers,
            steps: vec![],
            limits,
        })
    }
    pub fn qubits(&self) -> usize {
        self.qubits
    }
    /// Lengths of the classical registers.
    pub fn registers(&self) -> &[usize] {
        &self.registers
    }
    pub fn steps(&self) -> &[Step] {
        &self.steps
    }
    /// Number of measurements and resets.
    pub fn outcomes(&self) -> usize {
        let steps = self.steps.iter();
        let measured =
            steps.filter(|s| matches!(s.action, Action::Measure { .. } | Action::Reset(_)));
        measured.count()
    }
    fn bits(&self, register: usize) -> std::ops::Range<usize> {
        let start = self.registers[..register].iter().sum();
        start..start + self.registers[register]
    }
    fn check(&self, condition: Option<Condition>, qubit: usize, added: usize) -> Result<()> {
        if condition.is_some_and(|c| c.register >= self.registers.len()) {
            return Err(Error::InvalidClassicalBit);
        }
        if qubit >= self.qubits {
            return Err(Error::InvalidQubit);
        }
        if added > self.limits.max_gates - self.steps.len() {
            return Err(Error::ProgramLimit(Some("max_gates")));
        }
        Ok(())
    }
    /// Append a unitary operation, lowered to gates and an exact global phase.
    pub fn apply(
        &mut self,
        condition: Option<Condition>,
        operation: impl Into<Operation>,
    ) -> Result<()> {
        let program = Program::from_operations(self.qubits, &[operation.into()], self.limits)?;
        let gates = program.gates().iter().copied().map(Action::Gate);
        // Lowering multiplies a unitary operation only by a phase.
        let phase = Some(program.factor().phase).filter(|&p| p != P::ZERO);
        let actions: Vec<_> = gates.chain(phase.map(Action::GlobalPhase)).collect();
        // The operation has validated its qubits.
        self.check(condition, self.qubits.saturating_sub(1), actions.len())?;
        let steps = actions.into_iter().map(|action| Step { condition, action });
        self.steps.extend(steps);
        Ok(())
    }
    pub fn measure(
        &mut self,
        condition: Option<Condition>,
        qubit: usize,
        bit: usize,
    ) -> Result<()> {
        self.check(condition, qubit, 1)?;
        if bit >= self.registers.iter().sum() {
            return Err(Error::InvalidClassicalBit);
        }
        let action = Action::Measure { qubit, bit };
        self.steps.push(Step { condition, action });
        Ok(())
    }
    pub fn reset(&mut self, condition: Option<Condition>, qubit: usize) -> Result<()> {
        self.check(condition, qubit, 1)?;
        let action = Action::Reset(qubit);
        self.steps.push(Step { condition, action });
        Ok(())
    }
    /// Classical bits after a run with these outcomes. A measurement or reset that is not
    /// run has outcome false; None means that the outcomes contradict this.
    pub fn final_bits(&self, outcomes: &[bool]) -> Result<Option<Vec<bool>>> {
        if outcomes.len() != self.outcomes() {
            return Err(Error::ShapeMismatch);
        }
        let mut bits = vec![false; self.registers.iter().sum()];
        let mut outcomes = outcomes.iter();
        for step in &self.steps {
            let run = step.condition.is_none_or(|c| {
                let own = &bits[self.bits(c.register)];
                let value = |k: usize| k < 64 && c.value >> k & 1 == 1;
                let equal = own.iter().enumerate().all(|(k, &bit)| bit == value(k));
                equal && fits(c.value, own.len())
            });
            let (Action::Measure { .. } | Action::Reset(_)) = step.action else {
                continue;
            };
            let outcome = outcomes.next().is_some_and(|&outcome| outcome);
            if !run && outcome {
                return Ok(None);
            }
            if let (true, Action::Measure { bit, .. }) = (run, step.action) {
                bits[bit] = outcome;
            }
        }
        Ok(Some(bits))
    }
    /// One diagram with a Boolean variable for each outcome. For given outcomes it is the
    /// product of the gates that run and of the projectors onto the outcomes, without
    /// normalization, so its squared norm on a state is the probability. It is zero if
    /// `final_bits` is None. Conditions on n bits can need 2^n terms, bounded by `max_terms`.
    pub fn to_diagram(&self, max_terms: usize) -> Result<BooleanDiagram> {
        let mut builder = Builder::new(self.qubits, self.outcomes())?;
        let mut bits = vec![BooleanFunction::default(); self.registers.iter().sum()];
        let one = BooleanFunction::one();
        let mut variable = 0;
        for step in &self.steps {
            let mut run = one.clone();
            if let Some(c) = step.condition {
                let range = self.bits(c.register);
                if !fits(c.value, range.len()) {
                    run = BooleanFunction::default();
                }
                for (k, bit) in range.enumerate() {
                    let factor = if k < 64 && c.value >> k & 1 == 1 {
                        bits[bit].clone()
                    } else {
                        one.clone().plus(-1, &bits[bit])?
                    };
                    run = run.product(&factor, max_terms)?;
                }
            }
            match step.action {
                Action::Gate(gate) => builder.gate(gate, &run, run == one)?,
                Action::GlobalPhase(phase) => builder.global(&run.phase(phase)?)?,
                Action::Measure { qubit, bit } => {
                    builder.project(qubit, variable, &run, run == one)?;
                    let old = &bits[bit];
                    let outcome = BooleanFunction::variable(variable);
                    let kept = one.clone().plus(-1, &run)?.product(old, max_terms)?;
                    bits[bit] = run.product(&outcome, max_terms)?.plus(1, &kept)?;
                    variable += 1;
                }
                Action::Reset(qubit) => {
                    builder.project(qubit, variable, &run, run == one)?;
                    builder.h(qubit);
                    let flip = BooleanPhase::product(&[variable], P::ONE);
                    builder.phase(qubit, &flip)?;
                    builder.h(qubit);
                    variable += 1;
                }
            }
        }
        builder.finish()
    }
}
/// Whether a value can occur in a register of this length.
fn fits(value: u64, length: usize) -> bool {
    length >= 64 || value >> length == 0
}
struct Builder {
    diagram: BooleanDiagram,
    site: SiteId,
    /// Last node of each wire, and whether a Hadamard gate follows it.
    wires: Vec<(NodeId, bool)>,
    /// Nodes and edges are collected in a graph without outputs.
    graph: Graph,
    phases: Vec<(NodeId, BooleanPhase)>,
    global: BooleanPhase,
    sqrt2_power: i128,
}
impl Builder {
    fn new(qubits: usize, variables: usize) -> Result<Self> {
        let space = EuclideanSpace::new(0);
        let site = space.standard_site().ok_or(Error::UnknownSite)?;
        let diagram = BooleanDiagram::new(Graph::new(space.clone()), site, variables)?;
        let mut graph = Graph::new(space);
        let input = |_| Ok((graph.add_node(NodeKind::Boundary, site, None)?, false));
        let wires: Vec<_> = (0..qubits).map(input).collect::<Result<_>>()?;
        Ok(Self {
            diagram,
            site,
            wires,
            graph,
            phases: vec![],
            global: BooleanPhase::default(),
            sqrt2_power: 0,
        })
    }
    fn h(&mut self, qubit: usize) {
        self.wires[qubit].1 ^= true;
    }
    fn node(&mut self) -> Result<NodeId> {
        self.graph
            .add_node(NodeKind::ZSpider, self.site, Some(P::ZERO))
    }
    fn extend(&mut self, qubit: usize, node: NodeId) -> Result<()> {
        let (last, hadamard) = self.wires[qubit];
        let kind = if hadamard {
            EdgeKind::Hadamard
        } else {
            EdgeKind::Plain
        };
        self.graph.add_edge(last, node, kind)?;
        self.wires[qubit] = (node, false);
        Ok(())
    }
    /// A Z spider on a wire.
    fn phase(&mut self, qubit: usize, phase: &BooleanPhase) -> Result<NodeId> {
        let node = self.node()?;
        self.extend(qubit, node)?;
        self.phases.push((node, phase.clone()));
        Ok(node)
    }
    fn global(&mut self, phase: &BooleanPhase) -> Result<()> {
        self.global = self.global.checked_add(phase)?;
        Ok(())
    }
    fn hadamard_edge(&mut self, a: NodeId, b: NodeId) -> Result<()> {
        self.graph.add_edge(a, b, EdgeKind::Hadamard)?;
        Ok(())
    }
    /// (-1)^(a b run) for the basis values a and b of two Z spiders.
    fn sign(&mut self, [a, b]: [NodeId; 2], run: &BooleanFunction, always: bool) -> Result<()> {
        if always {
            self.sqrt2_power += 1;
            return self.hadamard_edge(a, b);
        }
        // 2 a b = a + b - (a xor b); the parity is a phase gadget with the factor sqrt(2).
        let half = run.phase(P::HALF)?;
        self.phases.push((a, half.clone()));
        self.phases.push((b, half));
        let [leaf, hub] = [self.node()?, self.node()?];
        for node in [leaf, a, b] {
            self.hadamard_edge(hub, node)?;
        }
        self.phases.push((leaf, run.phase(P::HALF.negated())?));
        self.sqrt2_power += 1;
        Ok(())
    }
    fn gate(&mut self, gate: Gate, run: &BooleanFunction, always: bool) -> Result<()> {
        let none = BooleanPhase::default();
        match gate {
            Gate::H(q) if always => self.h(q),
            Gate::H(q) => {
                // H = exp(-i pi / 4) S H S H S also holds with every phase times 0.
                let half = run.phase(P::HALF)?;
                self.phase(q, &half)?;
                self.h(q);
                self.phase(q, &half)?;
                self.h(q);
                self.phase(q, &half)?;
                self.global(&run.phase(P::new(-1, 4)?)?)?;
            }
            Gate::ZPhase { qubit, phase } => {
                self.phase(qubit, &run.phase(phase)?)?;
            }
            Gate::XPhase { qubit, phase } => {
                self.h(qubit);
                self.phase(qubit, &run.phase(phase)?)?;
                self.h(qubit);
            }
            Gate::Cnot { control, target } => {
                self.h(target);
                let a = self.phase(control, &none)?;
                let b = self.phase(target, &none)?;
                self.sign([a, b], run, always)?;
                self.h(target);
            }
        }
        Ok(())
    }
    /// The projector (1 + (-1)^m Z) / 2, or for a step that is not run, (1 + (-1)^m) / 2.
    fn project(
        &mut self,
        qubit: usize,
        m: usize,
        run: &BooleanFunction,
        always: bool,
    ) -> Result<()> {
        let sum = self.node()?;
        self.phases.push((sum, BooleanPhase::product(&[m], P::ONE)));
        let wire = self.phase(qubit, &BooleanPhase::default())?;
        self.sign([sum, wire], run, always)?;
        self.sqrt2_power -= 2;
        Ok(())
    }
    fn finish(mut self) -> Result<BooleanDiagram> {
        let inputs = 0..self.wires.len() as u64;
        let mut outputs = vec![];
        for qubit in 0..self.wires.len() {
            let output = self.graph.add_node(NodeKind::Boundary, self.site, None)?;
            self.extend(qubit, output)?;
            outputs.push(output);
        }
        self.graph
            .set_boundaries(inputs.map(NodeId).collect(), outputs)?;
        self.graph.multiply_factor(GlobalFactor {
            sqrt2_power: self.sqrt2_power,
            phase: P::ZERO,
        })?;
        let variables = self.diagram.variables();
        let mut diagram = BooleanDiagram::new(self.graph, self.site, variables)?;
        for (node, phase) in &self.phases {
            diagram.add_phase(*node, phase)?;
        }
        diagram.add_global_phase(&self.global)?;
        Ok(diagram)
    }
}
