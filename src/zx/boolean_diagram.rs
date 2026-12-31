// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! ZX diagrams whose phases depend on Boolean variables, such as measurement outcomes.
//! See `docs/specifications/classical-control.md`.
use crate::{
    EdgeKind, Error, GlobalFactor, Graph, NodeId, NodeKind, RationalPhase as P, Result, SiteId,
    simplify::{DecompositionLimits, SimplifyOptions, evaluate_closed, simplify},
};
use std::collections::{BTreeMap, BTreeSet};

/// A product of distinct variables, sorted; the empty product is one.
type Monomial = Vec<usize>;

fn sqrt_two(power: i128) -> GlobalFactor {
    GlobalFactor {
        sqrt2_power: power,
        phase: P::ZERO,
    }
}
/// n phase, modulo two.
fn times(phase: P, n: i128) -> Result<P> {
    let period = 2 * phase.denominator();
    let product = phase.numerator().checked_mul(n.rem_euclid(period));
    P::new(
        product.ok_or(Error::ArithmeticOverflow)?,
        phase.denominator(),
    )
}
fn union(a: &[usize], b: &[usize]) -> Monomial {
    let all: BTreeSet<_> = a.iter().chain(b).copied().collect();
    all.into_iter().collect()
}

/// A function of Boolean variables with integer values, as a polynomial.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(crate) struct BooleanFunction(BTreeMap<Monomial, i128>);
impl BooleanFunction {
    pub(crate) fn one() -> Self {
        Self([(vec![], 1)].into())
    }
    pub(crate) fn variable(k: usize) -> Self {
        Self([(vec![k], 1)].into())
    }
    fn add_term(&mut self, monomial: Monomial, value: i128) -> Result<()> {
        let entry = self.0.entry(monomial.clone()).or_default();
        *entry = entry.checked_add(value).ok_or(Error::ArithmeticOverflow)?;
        if *entry == 0 {
            self.0.remove(&monomial);
        }
        Ok(())
    }
    /// self + sign other.
    pub(crate) fn plus(mut self, sign: i128, other: &Self) -> Result<Self> {
        for (monomial, value) in &other.0 {
            let value = value.checked_mul(sign).ok_or(Error::ArithmeticOverflow)?;
            self.add_term(monomial.clone(), value)?;
        }
        Ok(self)
    }
    pub(crate) fn product(&self, other: &Self, max_terms: usize) -> Result<Self> {
        if self.0.len().saturating_mul(other.0.len()) > max_terms {
            return Err(Error::ConstructionLimit);
        }
        let mut result = Self::default();
        for (a, x) in &self.0 {
            for (b, y) in &other.0 {
                let value = x.checked_mul(*y).ok_or(Error::ArithmeticOverflow)?;
                result.add_term(union(a, b), value)?;
            }
        }
        Ok(result)
    }
    pub(crate) fn phase(&self, unit: P) -> Result<BooleanPhase> {
        let mut result = BooleanPhase::default();
        for (monomial, value) in &self.0 {
            result.add_term(monomial.clone(), times(unit, *value)?)?;
        }
        Ok(result)
    }
}

/// A phase, in units of pi and modulo two, that depends on Boolean variables. It is stored as
/// the unique polynomial without squares, so equal functions are equal values.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct BooleanPhase(BTreeMap<Monomial, P>);
impl BooleanPhase {
    /// The phase times the product of the variables; without variables, a constant.
    pub fn product(variables: &[usize], phase: P) -> Self {
        let term = (union(variables, &[]), phase);
        Self([term].into_iter().filter(|t| t.1 != P::ZERO).collect())
    }
    /// Sorted products of variables and their nonzero coefficients.
    pub fn terms(&self) -> impl Iterator<Item = (&[usize], P)> {
        self.0.iter().map(|(monomial, &p)| (&monomial[..], p))
    }
    fn add_term(&mut self, monomial: Monomial, phase: P) -> Result<()> {
        let old = self.0.remove(&monomial).unwrap_or(P::ZERO);
        let phase = old.checked_add(phase)?;
        if phase != P::ZERO {
            self.0.insert(monomial, phase);
        }
        Ok(())
    }
    pub fn checked_add(&self, other: &Self) -> Result<Self> {
        let mut result = self.clone();
        for (monomial, &phase) in &other.0 {
            result.add_term(monomial.clone(), phase)?;
        }
        Ok(result)
    }
    /// The phase if a variable has one of the values, times that value.
    fn when(&self, variable: usize) -> Result<Self> {
        let mut result = Self::default();
        for (monomial, &phase) in &self.0 {
            result.add_term(union(monomial, &[variable]), phase)?;
        }
        Ok(result)
    }
    fn variables(&self) -> usize {
        let last = self.0.keys().filter_map(|monomial| monomial.last());
        last.max().map_or(0, |k| k + 1)
    }
    /// The phase for these values. Variables beyond the slice return ShapeMismatch.
    pub fn value(&self, values: &[bool]) -> Result<P> {
        if self.variables() > values.len() {
            return Err(Error::ShapeMismatch);
        }
        let used = self.0.iter();
        let mut used = used.filter(|(monomial, _)| monomial.iter().all(|&k| values[k]));
        used.try_fold(P::ZERO, |sum, (_, &phase)| sum.checked_add(phase))
    }
}

/// A diagram on one site whose spider phases and global phase depend on Boolean variables.
/// It stands for one linear map for each value of the variables.
#[derive(Debug, Clone)]
pub struct BooleanDiagram {
    /// The diagram for zero variables, with constant phases.
    graph: Graph,
    site: SiteId,
    variables: usize,
    phases: BTreeMap<NodeId, BooleanPhase>,
    global: BooleanPhase,
}
impl BooleanDiagram {
    /// New nodes of derived diagrams are placed at `site`.
    pub fn new(graph: Graph, site: SiteId, variables: usize) -> Result<Self> {
        graph.validate()?;
        graph.space().site(site)?;
        Ok(Self {
            graph,
            site,
            variables,
            phases: BTreeMap::new(),
            global: BooleanPhase::default(),
        })
    }
    pub fn variables(&self) -> usize {
        self.variables
    }
    /// The diagram without the phases that depend on variables.
    pub fn graph(&self) -> &Graph {
        &self.graph
    }
    pub fn phases(&self) -> &BTreeMap<NodeId, BooleanPhase> {
        &self.phases
    }
    pub fn global_phase(&self) -> &BooleanPhase {
        &self.global
    }
    /// Add to the phase of a spider.
    pub fn add_phase(&mut self, node: NodeId, phase: &BooleanPhase) -> Result<()> {
        if phase.variables() > self.variables {
            return Err(Error::ShapeMismatch);
        }
        let own = self.graph.node(node)?.phase.ok_or(Error::InvalidPhase)?;
        let old = self.phases.get(&node).cloned().unwrap_or_default();
        let mut sum = old.checked_add(phase)?;
        let constant = sum.0.remove(&vec![]).unwrap_or(P::ZERO);
        self.graph.set_phase(node, own.checked_add(constant)?)?;
        if sum.0.is_empty() {
            self.phases.remove(&node);
        } else {
            self.phases.insert(node, sum);
        }
        Ok(())
    }
    pub fn add_global_phase(&mut self, phase: &BooleanPhase) -> Result<()> {
        if phase.variables() > self.variables {
            return Err(Error::ShapeMismatch);
        }
        self.global = self.global.checked_add(phase)?;
        Ok(())
    }
    /// The ordinary diagram for these values of the variables.
    pub fn substitute(&self, values: &[bool]) -> Result<Graph> {
        if values.len() != self.variables {
            return Err(Error::ShapeMismatch);
        }
        let mut graph = self.graph.clone();
        for (&node, phase) in &self.phases {
            let own = graph.node(node)?.phase.unwrap_or(P::ZERO);
            graph.set_phase(node, own.checked_add(phase.value(values)?)?)?;
        }
        let phase = self.global.value(values)?;
        let global = GlobalFactor {
            sqrt2_power: 0,
            phase,
        };
        graph.multiply_factor(global)?;
        Ok(graph)
    }
    /// One ordinary diagram for all values: each variable becomes an input, before the other
    /// inputs, and its basis state |0> or |1> selects the value. Products of variables are
    /// written with parities, so a product of k factors gives up to 2^k phase gadgets;
    /// `max_terms` bounds their number.
    pub fn to_graph(&self, max_terms: usize) -> Result<Graph> {
        let mut graph = self.graph.clone();
        let (mut inputs, mut copies) = (vec![], vec![]);
        for _ in 0..self.variables {
            let input = graph.add_node(NodeKind::Boundary, self.site, None)?;
            let copy = graph.add_node(NodeKind::ZSpider, self.site, Some(P::ZERO))?;
            graph.add_edge(input, copy, EdgeKind::Plain)?;
            inputs.push(input);
            copies.push(copy);
        }
        inputs.extend(self.graph.inputs());
        // Phases on parities of basis values, by the spiders that carry them.
        let mut parities: BTreeMap<Vec<NodeId>, P> = BTreeMap::new();
        let mut left = max_terms;
        let own = self.phases.iter().map(|(&node, phase)| (Some(node), phase));
        for (node, phase) in own.chain([(None, &self.global)]) {
            for (monomial, phase) in phase.terms() {
                let mut factors: Vec<_> = monomial.iter().map(|&k| copies[k]).collect();
                factors.extend(node);
                if factors.len() == 2 && phase == P::ONE {
                    // (-1)^(a b) is a Hadamard edge.
                    self.connect(&mut graph, factors[0], factors[1])?;
                    graph.multiply_factor(sqrt_two(1))?;
                    continue;
                }
                // The product of k bits is the sum over nonempty subsets T of
                // (-1)^(|T| - 1) / 2^(k - 1) times the parity of T.
                let subsets = 1usize.checked_shl(factors.len() as u32);
                let cost = subsets.filter(|_| factors.len() < 64);
                left = cost
                    .and_then(|cost| left.checked_sub(cost))
                    .ok_or(Error::ConstructionLimit)?;
                let power = 1i128 << factors.len().max(1) >> 1;
                let part = phase.denominator().checked_mul(power);
                let part = P::new(phase.numerator(), part.ok_or(Error::ArithmeticOverflow)?)?;
                for set in 1..1usize << factors.len() {
                    let chosen = (0..factors.len()).filter(|k| set >> k & 1 == 1);
                    let chosen: Vec<_> = chosen.map(|k| factors[k]).collect();
                    let sign = if chosen.len() % 2 == 0 {
                        part.negated()
                    } else {
                        part
                    };
                    let entry = parities.entry(chosen).or_insert(P::ZERO);
                    *entry = entry.checked_add(sign)?;
                }
                if factors.is_empty() {
                    graph.multiply_factor(GlobalFactor {
                        sqrt2_power: 0,
                        phase,
                    })?;
                }
            }
        }
        for (nodes, phase) in parities {
            if phase == P::ZERO {
                continue;
            }
            if let [node] = nodes[..] {
                let own = graph.node(node)?.phase.unwrap_or(P::ZERO);
                graph.set_phase(node, own.checked_add(phase)?)?;
                continue;
            }
            let leaf = graph.add_node(NodeKind::ZSpider, self.site, Some(phase))?;
            let hub = graph.add_node(NodeKind::ZSpider, self.site, Some(P::ZERO))?;
            self.connect(&mut graph, leaf, hub)?;
            for &node in &nodes {
                self.connect(&mut graph, hub, node)?;
            }
            graph.multiply_factor(sqrt_two(nodes.len() as i128 - 1))?;
        }
        graph.set_boundaries(inputs, self.graph.outputs().to_vec())?;
        graph.validate()?;
        Ok(graph)
    }
    /// (-1)^(a b) / sqrt(2) for the values a and b of two spiders in their own bases.
    fn connect(&self, graph: &mut Graph, a: NodeId, b: NodeId) -> Result<()> {
        let x = |node| graph.node(node).is_ok_and(|n| n.kind == NodeKind::XSpider);
        let kind = if x(a) == x(b) {
            EdgeKind::Hadamard
        } else {
            EdgeKind::Plain
        };
        graph.add_edge(a, b, kind)?;
        Ok(())
    }
    /// Simplify for all values of the variables at once. Outcomes that only cause Pauli
    /// corrections remain as phases that are multiples of one.
    pub fn simplify(&self, max_terms: usize, options: SimplifyOptions) -> Result<Self> {
        let report = simplify(&self.to_graph(max_terms)?, options)?;
        let graph = report.graph.graph().clone();
        let variables = graph.inputs()[..self.variables].to_vec();
        let site = graph
            .nodes()
            .next()
            .map_or(self.site, |(_, node)| node.site);
        let mut result = Self {
            graph,
            site,
            variables: self.variables,
            phases: BTreeMap::new(),
            global: BooleanPhase::default(),
        };
        for (k, input) in variables.into_iter().enumerate() {
            let value = BooleanPhase::product(&[k], P::ONE);
            let edge = result.graph.ports(input)?[0].edge;
            let edge = result.graph.edge(edge)?;
            // Graph-like diagrams attach each boundary by a plain edge to its own spider.
            let spider = edge.endpoints[usize::from(edge.endpoints[0] == input)];
            result.graph.remove_node(input)?;
            // The spider copies |m> through Hadamard edges to its neighbors, and H |m> is a
            // spider with phase m, divided by sqrt(2).
            let own =
                BooleanPhase::product(&[], result.graph.node(spider)?.phase.unwrap_or(P::ZERO));
            let own = own.checked_add(&result.phases.remove(&spider).unwrap_or_default())?;
            result.add_global_phase(&own.when(k)?)?;
            for port in result.graph.ports(spider)? {
                let far = result.graph.edge(port.edge)?.endpoints[1 - port.end];
                result.graph.multiply_factor(sqrt_two(-1))?;
                result.add_phase(far, &value)?;
            }
            result.graph.remove_node(spider)?;
        }
        result.remove_identities()?;
        result.graph.validate()?;
        Ok(result)
    }
    /// Join the two edges of every Z spider with two legs and phase zero.
    fn remove_identities(&mut self) -> Result<()> {
        let nodes = self.graph.nodes();
        let zero = nodes.filter(|(id, node)| {
            let constant = !self.phases.contains_key(id);
            constant && node.kind == NodeKind::ZSpider && node.phase == Some(P::ZERO)
        });
        for id in zero.map(|(id, _)| id).collect::<Vec<_>>() {
            let ports = self.graph.ports(id)?;
            if ports.len() != 2 || ports[0].edge == ports[1].edge {
                continue;
            }
            let [first, second] = [ports[0], ports[1]];
            let [a, b] = [first, second].map(|port| self.graph.edge(port.edge).cloned());
            let (a, b) = (a?, b?);
            let kind = if a.kind == b.kind {
                EdgeKind::Plain
            } else {
                EdgeKind::Hadamard
            };
            self.graph.remove_node(id)?;
            let ends = [a.endpoints[1 - first.end], b.endpoints[1 - second.end]];
            self.graph.add_edge(ends[0], ends[1], kind)?;
        }
        Ok(())
    }
    /// Whether both diagrams are the same map, including the scalar, for every value of the
    /// variables. The proof evaluates the inner products of the two maps exactly; its cost is
    /// exponential in the number of non-Clifford phases that remain after simplification, not
    /// in the number of wires or variables.
    pub fn equals(&self, other: &Self, limits: DecompositionLimits) -> Result<bool> {
        let shape = |d: &Self| [d.variables, d.graph.inputs().len(), d.graph.outputs().len()];
        if shape(self) != shape(other) {
            return Err(Error::BoundaryTypeMismatch);
        }
        let [a, b] = [self, other].map(|d| d.to_graph(limits.max_terms));
        let (a, b) = (a?, b?);
        let inner = |a: &Graph, b: &Graph| -> Result<_> {
            let closed = a.adjoint()?.compose_compatible(b)?.trace()?;
            Ok(evaluate_closed(&closed, limits)?.value)
        };
        // |a - b|^2 = <a,a> - <a,b> - <b,a> + <b,b>.
        let product = inner(&a, &b)?;
        let cross = product.checked_add(product.conjugate()?)?;
        Ok(inner(&a, &a)?.checked_add(inner(&b, &b)?)? == cross)
    }
}
