// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Cancellation and phase addition through commuting gates.
//!
//! Every H is moved to the end of the circuit. A CNOT then becomes a controlled Pauli
//! gate with a Z or X leg on each wire, and a phase becomes a Z or X rotation. Gates
//! commute if their legs agree on every shared wire. Each wire is cut into maximal runs
//! of equal legs, so a gate reaches every gate that is in the last run of all its wires.
use super::{Program, ProgramLimits};
use crate::{RationalPhase as P, Result, circuit::Gate};
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
struct Leg {
    wire: usize,
    /// True for an X leg after moving H gates to the end.
    x: bool,
    run: usize,
}
#[derive(Clone, Copy)]
enum Item {
    Rotation(Leg),
    /// The legs and the H parity of both wires in the source.
    Pair([Leg; 2], [bool; 2]),
}
struct Run {
    x: bool,
    id: usize,
    live: usize,
    rotation: Option<usize>,
    /// Pairs by the other wire and its leg.
    pairs: BTreeMap<(usize, bool), usize>,
}
#[derive(Default)]
struct Commuter {
    items: Vec<Option<Item>>,
    /// The angle of each rotation.
    sums: Vec<P>,
    runs: Vec<Vec<Run>>,
    next_run: usize,
}
#[derive(Default)]
pub(super) struct Counts {
    pub cancellations: usize,
    pub merges: usize,
}
impl Commuter {
    fn push(&mut self, item: Item, phase: P) {
        self.items.push(Some(item));
        self.sums.push(phase);
    }
    /// The last run of a wire, started if its legs differ.
    fn enter(&mut self, wire: usize, x: bool) -> Leg {
        let runs = &mut self.runs[wire];
        if runs.last().is_none_or(|run| run.x != x) {
            self.next_run += 1;
            runs.push(Run {
                x,
                id: self.next_run,
                live: 0,
                rotation: None,
                pairs: BTreeMap::new(),
            });
        }
        let run = runs.len() - 1;
        Leg {
            wire,
            x,
            run: runs[run].id,
        }
    }
    fn last(&mut self, wire: usize) -> &mut Run {
        self.runs[wire].last_mut().unwrap()
    }
    /// Forget one member of the last run, or an unused new run.
    fn leave(&mut self, wire: usize, members: usize) {
        let run = self.last(wire);
        run.live -= members;
        if run.live == 0 {
            self.runs[wire].pop();
        }
    }
    fn rotate(&mut self, wire: usize, x: bool, phase: P, counts: &mut Counts) -> Result<()> {
        let leg = self.enter(wire, x);
        let index = self.items.len();
        let run = self.last(wire);
        let Some(earlier) = run.rotation else {
            run.rotation = Some(index);
            run.live += 1;
            self.push(Item::Rotation(leg), phase);
            return Ok(());
        };
        counts.merges += 1;
        let sum = self.sums[earlier].checked_add(phase)?;
        self.sums[earlier] = sum;
        if sum == P::ZERO {
            self.items[earlier] = None;
            self.last(wire).rotation = None;
            self.leave(wire, 1);
        }
        Ok(())
    }
    fn pair(&mut self, wires: [usize; 2], x: [bool; 2], frames: [bool; 2], counts: &mut Counts) {
        let legs = [self.enter(wires[0], x[0]), self.enter(wires[1], x[1])];
        let index = self.items.len();
        let twin = self.last(wires[0]).pairs.get(&(wires[1], x[1])).copied();
        // Both gates must lie in the last run of the second wire too.
        let twin = twin.filter(
            |&i| matches!(self.items[i], Some(Item::Pair(old, _)) if old[1].run == legs[1].run),
        );
        if let Some(earlier) = twin {
            self.items[earlier] = None;
            self.last(wires[0]).pairs.remove(&(wires[1], x[1]));
            self.leave(wires[0], 1);
            self.leave(wires[1], 1);
            counts.cancellations += 1;
            return;
        }
        self.last(wires[0]).pairs.insert((wires[1], x[1]), index);
        for wire in wires {
            self.last(wire).live += 1;
        }
        self.push(Item::Pair(legs, frames), P::ZERO);
    }
}
/// None means that no gate cancels or merges. Otherwise the gate count decreases.
pub(super) fn commute(
    program: &Program,
    limits: ProgramLimits,
) -> Result<Option<(Program, Counts)>> {
    let n = program.qubits();
    let mut counts = Counts::default();
    let mut commuter = Commuter {
        runs: (0..n).map(|_| vec![]).collect(),
        ..Default::default()
    };
    let mut frame = vec![false; n];
    let mut hadamards = 0;
    for &gate in program.gates() {
        match gate {
            Gate::H(q) => {
                frame[q] ^= true;
                hadamards += 1;
            }
            Gate::ZPhase { qubit: q, phase } => {
                commuter.rotate(q, frame[q], phase, &mut counts)?;
            }
            Gate::XPhase { qubit: q, phase } => {
                commuter.rotate(q, !frame[q], phase, &mut counts)?;
            }
            Gate::Cnot { control, target } => {
                let mut ends = [(control, frame[control]), (target, !frame[target])];
                ends.sort_unstable();
                let [(a, xa), (b, xb)] = ends;
                commuter.pair([a, b], [xa, xb], [frame[a], frame[b]], &mut counts);
            }
        }
    }
    if counts.cancellations + counts.merges == 0 {
        return Ok(None);
    }
    // Restore H gates. The source parities are always possible for the kept gates, and
    // the choices below never need more H gates than following them.
    let mut current = vec![false; n];
    let mut gates = vec![];
    let items = commuter.items.into_iter().zip(commuter.sums);
    for (item, phase) in items.filter_map(|(item, phase)| Some((item?, phase))) {
        match item {
            Item::Rotation(leg) => {
                let qubit = leg.wire;
                gates.push(if leg.x == current[qubit] {
                    Gate::ZPhase { qubit, phase }
                } else {
                    Gate::XPhase { qubit, phase }
                });
            }
            Item::Pair(legs, frames) => {
                let wires = legs.map(|leg| leg.wire);
                let differs = [0, 1].map(|k| current[wires[k]] != frames[k]);
                // If both parities differ, the CNOT with exchanged roles needs no H.
                if differs != [true, true] {
                    for k in [0, 1] {
                        if differs[k] {
                            gates.push(Gate::H(wires[k]));
                            current[wires[k]] = frames[k];
                        }
                    }
                }
                let [a, b] = wires;
                gates.push(if legs[0].x == current[a] {
                    Gate::Cnot {
                        control: a,
                        target: b,
                    }
                } else {
                    Gate::Cnot {
                        control: b,
                        target: a,
                    }
                });
            }
        }
    }
    let ends = (0..n).filter(|&q| current[q] != frame[q]);
    gates.extend(ends.map(Gate::H));
    let kept = gates.iter().filter(|g| matches!(g, Gate::H(_))).count();
    counts.cancellations += (hadamards - kept) / 2;
    let mut result = Program::new(n, gates, limits)?;
    result.multiply_scalar(program.scalar())?;
    result.inherit_factor(program);
    Ok(Some((result, counts)))
}
