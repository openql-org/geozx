// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::{RoutingOptions, RoutingReport, WeightedCouplingMap, route::Builder};
use crate::{Error, Result, circuit::Gate, program::Program};
use std::{cmp::Reverse, collections::BinaryHeap};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PlacementPolicy {
    RestoreEachGate,
    RestoreAtEnd,
}
#[derive(Debug, Clone, Copy)]
pub struct WeightedRoutingOptions {
    pub routing: RoutingOptions,
    pub placement: PlacementPolicy,
}
impl Default for WeightedRoutingOptions {
    fn default() -> Self {
        Self {
            routing: RoutingOptions::default(),
            placement: PlacementPolicy::RestoreAtEnd,
        }
    }
}
#[derive(Debug, Clone)]
pub struct WeightedRoutingReport {
    pub routing: RoutingReport,
    pub native_cost: u128,
    pub movement_swaps: usize,
    pub restoration_swaps: usize,
    /// Logical-to-physical indices immediately before final restoration.
    pub placement_before_restore: Vec<usize>,
}
fn emit_cnot(builder: &mut Builder, map: &WeightedCouplingMap, a: usize, b: usize) -> Result<()> {
    if map.cnot_plan(a, b)?.1 {
        builder.reversed_cnot(a, b)
    } else {
        builder.cnot(&map.map, a, b)
    }
}
fn emit_swap(builder: &mut Builder, map: &WeightedCouplingMap, a: usize, b: usize) -> Result<()> {
    let (a, b) = if map.swap_plan(a, b)?.1 {
        (b, a)
    } else {
        (a, b)
    };
    for (a, b) in [(a, b), (b, a), (a, b)] {
        emit_cnot(builder, map, a, b)?;
    }
    builder.swaps += 1;
    Ok(())
}
fn update_placement(logical: &mut [usize], physical: &mut [usize], a: usize, b: usize) {
    physical.swap(a, b);
    logical[physical[a]] = a;
    logical[physical[b]] = b;
}
/// Reverse multi-source Dijkstra: the last edge is a CNOT, earlier edges are SWAPs.
fn path(
    builder: &mut Builder,
    map: &WeightedCouplingMap,
    source: usize,
    target: usize,
    multiplier: u128,
) -> Result<Vec<usize>> {
    let n = map.map.qubits();
    builder.charge(n.checked_mul(2).ok_or(Error::RoutingLimit)?)?;
    let mut distance = vec![u128::MAX; n];
    let mut next = vec![usize::MAX; n];
    let mut queue = BinaryHeap::new();
    for &a in &map.map.adjacency[target] {
        builder.charge(1)?;
        let cost = map.cnot_plan(a, target)?.0;
        distance[a] = cost;
        next[a] = target;
        queue.push(Reverse((cost, a)));
    }
    while let Some(Reverse((cost, a))) = queue.pop() {
        builder.charge(1)?;
        if cost != distance[a] {
            continue;
        }
        if a == source {
            let mut result = vec![a];
            while *result.last().unwrap() != target {
                result.push(next[*result.last().unwrap()]);
            }
            return Ok(result);
        }
        for &b in &map.map.adjacency[a] {
            builder.charge(1)?;
            if b == target {
                continue;
            }
            let candidate = cost
                .checked_add(multiplier * map.swap_plan(a, b)?.0)
                .ok_or(Error::ArithmeticOverflow)?;
            if candidate < distance[b] {
                builder.charge(1)?;
                distance[b] = candidate;
                next[b] = a;
                queue.push(Reverse((candidate, b)));
            }
        }
    }
    Err(Error::NoRoute)
}
/// Cost-aware routing, optionally retaining physical placement between logical gates.
/// Both policies restore identity output placement and preserve the complete map.
pub fn route_weighted(
    program: &Program,
    map: &WeightedCouplingMap,
    options: WeightedRoutingOptions,
) -> Result<WeightedRoutingReport> {
    let n = program.qubits();
    if n != map.map.qubits() {
        return Err(Error::ShapeMismatch);
    }
    if n > options.routing.limits.max_qubits
        || program.gates().len() > options.routing.limits.max_gates
    {
        return Err(Error::ProgramLimit);
    }
    let mut builder = Builder::new(options.routing);
    builder.charge(n.checked_mul(2).ok_or(Error::RoutingLimit)?)?;
    let mut logical: Vec<_> = (0..n).collect();
    let mut physical = logical.clone();
    let mut history = vec![];
    let mut movement_swaps = 0;
    let mut restoration_swaps = 0;
    for &gate in program.gates() {
        builder.charge(1)?;
        match gate {
            Gate::Cnot { control, target } => {
                let (control, target) = (logical[control], logical[target]);
                let multiplier = if options.placement == PlacementPolicy::RestoreEachGate {
                    2
                } else {
                    1
                };
                let path = path(&mut builder, map, control, target, multiplier)?;
                let moves: Vec<_> = path[..path.len() - 1]
                    .windows(2)
                    .map(|p| (p[0], p[1]))
                    .collect();
                for &(a, b) in &moves {
                    emit_swap(&mut builder, map, a, b)?;
                    update_placement(&mut logical, &mut physical, a, b);
                    movement_swaps += 1;
                }
                emit_cnot(&mut builder, map, path[path.len() - 2], target)?;
                if options.placement == PlacementPolicy::RestoreEachGate {
                    for &(a, b) in moves.iter().rev() {
                        emit_swap(&mut builder, map, a, b)?;
                        update_placement(&mut logical, &mut physical, a, b);
                        restoration_swaps += 1;
                    }
                } else {
                    history.extend(moves);
                }
            }
            Gate::H(q) => builder.emit(Gate::H(logical[q]))?,
            Gate::ZPhase { qubit, phase } => builder.emit(Gate::ZPhase {
                qubit: logical[qubit],
                phase,
            })?,
            Gate::XPhase { qubit, phase } => builder.emit(Gate::XPhase {
                qubit: logical[qubit],
                phase,
            })?,
        }
    }
    let placement_before_restore = logical;
    for &(a, b) in history.iter().rev() {
        emit_swap(&mut builder, map, a, b)?;
        restoration_swaps += 1;
    }
    // The scan has an explicit budget distinct from Program validation and verification.
    builder.charge(builder.gates.len())?;
    let routing = builder.finish(program)?;
    let native_cost = map.program_cost(&routing.program)?;
    Ok(WeightedRoutingReport {
        routing,
        native_cost,
        movement_swaps,
        restoration_swaps,
        placement_before_restore,
    })
}
