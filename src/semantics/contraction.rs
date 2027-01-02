// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Exact variable elimination with local equality constraints and explicit resource budgets.
use crate::disjoint_set::Union;
use crate::{
    Cyclotomic8 as C8, EdgeKind, Error, EvaluationLimits, Graph, Matrix, NodeKind, Result,
};
use std::collections::{BTreeMap, BTreeSet};

/// Coefficient domains share exactly the same bounded contraction algorithm.
pub(crate) trait Coefficient: Copy + PartialEq {
    const ZERO: Self;
    const ONE: Self;
    fn from_phase(phase: crate::RationalPhase) -> Result<Self>;
    fn from_scalar(value: C8) -> Result<Self>;
    fn with_factor(self, factor: crate::GlobalFactor) -> Result<Self>;
    fn inv_sqrt_two() -> Self;
    fn checked_neg(self) -> Result<Self>;
    fn checked_add(self, rhs: Self) -> Result<Self>;
    fn checked_sub(self, rhs: Self) -> Result<Self>;
    fn checked_mul(self, rhs: Self) -> Result<Self>;
}
impl Coefficient for C8 {
    const ZERO: Self = C8::ZERO;
    const ONE: Self = C8::ONE;
    fn from_phase(phase: crate::RationalPhase) -> Result<Self> {
        C8::from_phase(phase)
    }
    fn from_scalar(value: C8) -> Result<Self> {
        Ok(value)
    }
    fn with_factor(self, factor: crate::GlobalFactor) -> Result<Self> {
        factor.apply_to_cyclotomic8(self)
    }
    fn inv_sqrt_two() -> Self {
        C8::inv_sqrt_two()
    }
    fn checked_neg(self) -> Result<Self> {
        C8::checked_neg(self)
    }
    fn checked_add(self, rhs: Self) -> Result<Self> {
        C8::checked_add(self, rhs)
    }
    fn checked_sub(self, rhs: Self) -> Result<Self> {
        C8::checked_sub(self, rhs)
    }
    fn checked_mul(self, rhs: Self) -> Result<Self> {
        C8::checked_mul(self, rhs)
    }
}

struct Budget {
    remaining: usize,
    max_entries: usize,
}
impl Budget {
    fn charge(&mut self, work: usize) -> Result<()> {
        self.remaining = self
            .remaining
            .checked_sub(work)
            .ok_or(Error::EvaluationLimit(Some("max_work")))?;
        Ok(())
    }
    fn size(&self, bits: usize) -> Result<usize> {
        let size = 1usize
            .checked_shl(
                u32::try_from(bits)
                    .ok()
                    .ok_or(Error::EvaluationLimit(None))?,
            )
            .ok_or(Error::EvaluationLimit(None))?;
        if size > self.max_entries {
            return Err(Error::EvaluationLimit(Some("max_entries")));
        }
        Ok(size)
    }
}
#[derive(Clone)]
enum Weight<C = C8> {
    Z(C),
    X(C, C),
    H,
}
struct Template<C = C8> {
    legs: Vec<usize>,
    weight: Weight<C>,
}
struct Factor<C = C8> {
    scope: Vec<usize>,
    data: Vec<C>,
}
fn instantiate<C: Coefficient>(
    template: &Template<C>,
    fixed: &[Option<usize>],
    budget: &mut Budget,
) -> Result<Factor<C>> {
    let scope: Vec<_> = template
        .legs
        .iter()
        .copied()
        .filter(|&v| fixed[v].is_none())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let size = budget.size(scope.len())?;
    budget.charge(
        size.checked_mul(template.legs.len() + 1)
            .ok_or(Error::EvaluationLimit(None))?,
    )?;
    let mut data = Vec::with_capacity(size);
    for assignment in 0..size {
        let bit = |v: usize| -> Result<usize> {
            if let Some(value) = fixed[v] {
                return Ok(value);
            }
            let position = scope.binary_search(&v).map_err(|_| Error::ShapeMismatch)?;
            Ok((assignment >> position) & 1)
        };
        let value = match template.weight {
            Weight::Z(phase) => {
                if bit(template.legs[0])? == 0 {
                    C::ONE
                } else {
                    phase
                }
            }
            Weight::H => {
                if bit(template.legs[0])? & bit(template.legs[1])? == 1 {
                    C::inv_sqrt_two().checked_neg()?
                } else {
                    C::inv_sqrt_two()
                }
            }
            Weight::X(phase, normal) => {
                let parity = template
                    .legs
                    .iter()
                    .try_fold(0, |x, &v| -> Result<usize> { Ok(x ^ bit(v)?) })?;
                normal.checked_mul(if parity == 0 {
                    C::ONE.checked_add(phase)?
                } else {
                    C::ONE.checked_sub(phase)?
                })?
            }
        };
        data.push(value);
    }
    Ok(Factor { scope, data })
}
fn eliminate<C: Coefficient>(
    factors: &mut Vec<Factor<C>>,
    variable: usize,
    budget: &mut Budget,
) -> Result<()> {
    let mut rest = vec![];
    let mut bucket = vec![];
    for factor in factors.drain(..) {
        if factor.scope.contains(&variable) {
            bucket.push(factor);
        } else {
            rest.push(factor);
        }
    }
    let scope: Vec<_> = bucket
        .iter()
        .flat_map(|f| f.scope.iter().copied())
        .filter(|&v| v != variable)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let size = budget.size(scope.len())?;
    budget.charge(
        size.checked_mul(2)
            .and_then(|n| n.checked_mul(bucket.len().max(1)))
            .ok_or(Error::EvaluationLimit(None))?,
    )?;
    let mut data = vec![C::ZERO; size];
    for (assignment, entry) in data.iter_mut().enumerate() {
        for bit in 0..2 {
            let mut product = C::ONE;
            for factor in &bucket {
                let mut index = 0;
                for (j, &v) in factor.scope.iter().enumerate() {
                    let value = if v == variable {
                        bit
                    } else {
                        (assignment >> scope.binary_search(&v).map_err(|_| Error::ShapeMismatch)?)
                            & 1
                    };
                    index |= value << j;
                }
                product = product.checked_mul(factor.data[index])?;
                if product == C::ZERO {
                    break;
                }
            }
            *entry = entry.checked_add(product)?;
        }
    }
    rest.push(Factor { scope, data });
    *factors = rest;
    Ok(())
}
fn contract<C: Coefficient>(
    mut factors: Vec<Factor<C>>,
    mut variables: BTreeSet<usize>,
    scalar: C,
    budget: &mut Budget,
) -> Result<C> {
    while !variables.is_empty() {
        let v = variables
            .iter()
            .min_by_key(|&&v| {
                factors
                    .iter()
                    .filter(|f| f.scope.contains(&v))
                    .flat_map(|f| f.scope.iter().copied())
                    .collect::<BTreeSet<_>>()
                    .len()
            })
            .copied()
            .ok_or(Error::ShapeMismatch)?;
        eliminate(&mut factors, v, budget)?;
        variables.remove(&v);
    }
    let mut value = scalar;
    for factor in factors {
        value = value.checked_mul(factor.data[0])?;
    }
    Ok(value)
}

/// Default exact evaluator: fold local equality constraints, fix boundary bits,
/// and eliminate internal binary indices using the smallest current factor scope.
/// max_entries bounds both output and intermediate factors; max_work bounds
/// charged factor construction/elimination across the entire output matrix.
pub(crate) fn evaluate_coeff<C: Coefficient>(
    graph: &Graph,
    limits: EvaluationLimits,
) -> Result<(usize, usize, Vec<C>)> {
    graph.validate()?;
    let edge_count = graph.edges().count();
    if edge_count > limits.max_edges {
        return Err(Error::EvaluationLimit(Some("max_edges")));
    }
    let mut budget = Budget {
        remaining: limits.max_work,
        max_entries: limits.max_entries,
    };
    budget.charge(
        graph
            .nodes()
            .count()
            .checked_add(edge_count)
            .and_then(|n| n.checked_add(1))
            .ok_or(Error::EvaluationLimit(None))?,
    )?;
    let boundary_count = graph
        .inputs()
        .len()
        .checked_add(graph.outputs().len())
        .ok_or(Error::EvaluationLimit(None))?;
    let count = budget.size(boundary_count)?;
    let ports = edge_count
        .checked_mul(2)
        .ok_or(Error::EvaluationLimit(None))?;
    let mut union = Union::new(ports);
    let mut legs: BTreeMap<_, Vec<usize>> = graph.nodes().map(|(id, _)| (id, vec![])).collect();
    let mut hadamards = vec![];
    for (j, (_, edge)) in graph.edges().enumerate() {
        legs.get_mut(&edge.endpoints[0])
            .ok_or(Error::UnknownNode)?
            .push(2 * j);
        legs.get_mut(&edge.endpoints[1])
            .ok_or(Error::UnknownNode)?
            .push(2 * j + 1);
        if edge.kind == EdgeKind::Hadamard {
            hadamards.push([2 * j, 2 * j + 1]);
        } else {
            union.join(2 * j, 2 * j + 1);
        }
    }
    C::from_phase(graph.factor().phase)?;
    let mut phases = BTreeMap::new();
    for (id, node) in graph.nodes() {
        if let Some(phase) = node.phase {
            phases.insert(id, C::from_phase(phase)?);
        }
        if matches!(node.kind, NodeKind::ZSpider | NodeKind::Identity) {
            let node_legs = &legs[&id];
            if let Some(&first) = node_legs.first() {
                for &leg in &node_legs[1..] {
                    union.join(first, leg);
                }
            }
        }
    }
    for node_legs in legs.values_mut() {
        for leg in node_legs {
            *leg = union.root(*leg);
        }
    }
    let variables: BTreeSet<_> = (0..ports).map(|j| union.root(j)).collect();
    let mut templates = vec![];
    let mut scalar = C::from_scalar(graph.scalar())?;
    for (id, node) in graph.nodes() {
        let node_legs = legs.remove(&id).ok_or(Error::UnknownNode)?;
        match node.kind {
            NodeKind::Boundary | NodeKind::Identity => {}
            NodeKind::Hadamard => templates.push(Template {
                legs: node_legs,
                weight: Weight::H,
            }),
            NodeKind::ZSpider | NodeKind::XSpider => {
                let phase = phases[&id];
                if node_legs.is_empty() {
                    scalar = scalar.checked_mul(C::ONE.checked_add(phase)?)?;
                    continue;
                }
                if node.kind == NodeKind::ZSpider {
                    templates.push(Template {
                        legs: vec![node_legs[0]],
                        weight: Weight::Z(phase),
                    });
                } else {
                    let mut normal = C::ONE;
                    for _ in &node_legs {
                        normal = normal.checked_mul(C::inv_sqrt_two())?;
                    }
                    templates.push(Template {
                        legs: node_legs,
                        weight: Weight::X(phase, normal),
                    });
                }
            }
        }
    }
    for [a, b] in hadamards {
        templates.push(Template {
            legs: vec![union.root(a), union.root(b)],
            weight: Weight::H,
        });
    }
    let mut boundary_roots = vec![];
    for &id in graph.outputs().iter().chain(graph.inputs()) {
        let port = graph.ports(id)?[0];
        let index = graph
            .edges()
            .position(|(id, _)| id == port.edge)
            .ok_or(Error::UnknownEdge)?;
        boundary_roots.push(union.root(2 * index + port.end));
    }
    let mut data = vec![C::ZERO; count];
    for (boundary, entry) in data.iter_mut().enumerate() {
        budget.charge(1)?;
        let mut fixed = vec![None; ports];
        let mut compatible = true;
        for (j, &root) in boundary_roots.iter().enumerate() {
            let value = (boundary >> (boundary_count - 1 - j)) & 1;
            if fixed[root].is_some_and(|old| old != value) {
                compatible = false;
                break;
            }
            fixed[root] = Some(value);
        }
        if !compatible {
            continue;
        }
        let mut factors = vec![];
        for template in &templates {
            factors.push(instantiate(template, &fixed, &mut budget)?);
        }
        let free = variables
            .iter()
            .copied()
            .filter(|&v| fixed[v].is_none())
            .collect();
        *entry = contract(factors, free, scalar, &mut budget)?.with_factor(graph.factor())?;
    }
    Ok((graph.inputs().len(), graph.outputs().len(), data))
}

/// Exact Clifford+T contraction; arbitrary rational phases remain explicit errors.
pub fn evaluate(graph: &Graph, limits: EvaluationLimits) -> Result<Matrix> {
    let (inputs, outputs, data) = evaluate_coeff::<C8>(graph, limits)?;
    Matrix::new(inputs, outputs, data, limits)
}

#[cfg(test)]
#[path = "../../tests/unit/contraction.rs"]
mod tests;
#[cfg(test)]
use crate::Cyclotomic8 as C;
