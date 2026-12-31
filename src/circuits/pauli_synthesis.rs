// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Resynthesis of a program as Pauli rotations followed by one Clifford operator.
use crate::{
    Cyclotomic8 as C, Error, GlobalFactor, RationalPhase as P, Result,
    circuit::Gate,
    net::is_clifford,
    pauli::PauliRow,
    program::{Program, ProgramLimits},
    simplify::{Equivalence, check_equivalence},
    stabilizer::conjugate,
};

#[derive(Debug, Clone, Copy)]
pub struct PauliSynthesisOptions {
    pub limits: ProgramLimits,
    /// Rotations examined together when the next gate is chosen.
    pub window: usize,
    /// Comparisons of Pauli axes. If they run out, the source is returned.
    pub max_work: usize,
}
impl Default for PauliSynthesisOptions {
    fn default() -> Self {
        Self {
            limits: ProgramLimits::default(),
            window: 64,
            max_work: 1 << 30,
        }
    }
}
#[derive(Debug, Clone)]
pub struct PauliSynthesisReport {
    /// The new program, or the source if the new one is not smaller.
    pub program: Program,
    /// Non-Clifford rotations, which the synthesis neither merges nor splits.
    pub rotations: usize,
    pub cnot_before: usize,
    pub cnot_after: usize,
    pub replaced: bool,
    /// False if `max_work` or the gate limit ended the synthesis.
    pub complete: bool,
}

/// One tensor factor as (x, z), and the change of (P_i, P_j) by the controlled Pauli
/// gate that applies B on wire j when wire i is in the -1 eigenspace of A.
type Axis = (bool, bool);
const I: Axis = (false, false);
const AXES: [Axis; 3] = [(true, false), (true, true), (false, true)];
fn anticommute(p: Axis, q: Axis) -> bool {
    (p.0 & q.1) ^ (p.1 & q.0)
}
fn times(p: Axis, q: Axis) -> Axis {
    (p.0 ^ q.0, p.1 ^ q.1)
}
fn axis(row: &PauliRow, q: usize) -> Axis {
    (row.x[q], row.z[q])
}
#[derive(Clone, Copy)]
struct Entangler {
    wires: [usize; 2],
    axes: [Axis; 2],
}
impl Entangler {
    fn act(&self, row: &PauliRow) -> [Axis; 2] {
        let [p, q] = self.wires.map(|w| axis(row, w));
        let [a, b] = self.axes;
        [
            if anticommute(q, b) { times(p, a) } else { p },
            if anticommute(p, a) { times(q, b) } else { q },
        ]
    }
    /// Decrease of the number of wires on which the row acts.
    fn weight_gain(&self, row: &PauliRow) -> i64 {
        let count = |axes: [Axis; 2]| axes.iter().filter(|&&p| p != I).count() as i64;
        count(self.wires.map(|w| axis(row, w))) - count(self.act(row))
    }
    /// Decrease of `pair_cost` for the images of one X and one Z.
    fn pair_gain(&self, [x, z]: &[PauliRow; 2]) -> i64 {
        let old = self.wires.map(|w| wire_cost(axis(x, w), axis(z, w)));
        let ([a, b], [c, d]) = (self.act(x), self.act(z));
        old[0] + old[1] - wire_cost(a, c) - wire_cost(b, d)
    }
}
/// Twice the number of entangling gates charged to one wire of an anticommuting pair. An
/// odd number of wires anticommutes; two of them become commuting ones by one gate, and
/// one gate clears a commuting wire. A pair on one wire therefore has cost 3.
fn wire_cost(p: Axis, q: Axis) -> i64 {
    match (p == I && q == I, anticommute(p, q)) {
        (true, _) => 0,
        (_, true) => 3,
        _ => 2,
    }
}
fn pair_cost([x, z]: &[PauliRow; 2]) -> i64 {
    (0..x.x.len())
        .map(|q| wire_cost(axis(x, q), axis(z, q)))
        .sum()
}
fn support(row: &PauliRow) -> Vec<usize> {
    let wires = 0..row.x.len();
    wires.filter(|&q| axis(row, q) != I).collect()
}

struct Synthesis {
    /// Axis and angle of each remaining rotation in time order. A rotation (P, t) is the
    /// projector onto P = 1 plus exp(i pi t) times the projector onto P = -1.
    rotations: Vec<(PauliRow, P)>,
    /// Images of X and Z of each output wire at the inputs of the remaining Clifford.
    frame: Vec<[PauliRow; 2]>,
    gates: Vec<Gate>,
    /// Phase of the emitted rotations with negative axes.
    phase: P,
    work: usize,
    max_gates: usize,
}
impl Synthesis {
    /// Commute all non-Clifford phases to the inputs of the Clifford gates.
    fn new(program: &Program, options: &PauliSynthesisOptions) -> Option<(Self, Vec<Gate>)> {
        let n = program.qubits();
        let mut result = Self {
            rotations: vec![],
            frame: vec![],
            gates: vec![],
            phase: P::ZERO,
            work: options.max_work,
            max_gates: options.limits.max_gates,
        };
        for q in 0..n {
            let mut pair = [PauliRow::identity(n), PauliRow::identity(n)];
            pair[0].x[q] = true;
            pair[1].z[q] = true;
            result.frame.push(pair);
        }
        let mut clifford = vec![];
        for &gate in program.gates() {
            result.charge(n)?;
            match gate {
                Gate::H(q) => result.frame[q].swap(0, 1),
                Gate::Cnot { control, target } => {
                    // X_c -> X_c X_t and Z_t -> Z_c Z_t.
                    let [x, _] = result.frame[target].clone();
                    result.frame[control][0].multiply(&x);
                    let [_, z] = result.frame[control].clone();
                    result.frame[target][1].multiply(&z);
                }
                Gate::ZPhase { qubit, phase } | Gate::XPhase { qubit, phase } => {
                    let own = usize::from(matches!(gate, Gate::ZPhase { .. }));
                    let axis = result.frame[qubit][own].clone();
                    if !is_clifford(phase) {
                        result.rotations.push((axis, phase));
                        continue;
                    }
                    // A quarter turn about P sends the inverse image of an anticommuting
                    // Q to i P Q.
                    for _ in 0..phase.numerator() * (2 / phase.denominator()) {
                        let mut image = axis.clone();
                        image.multiply(&result.frame[qubit][1 - own]);
                        image.phase = (image.phase + 1) % 4;
                        result.frame[qubit][1 - own] = image;
                    }
                }
            }
            clifford.push(gate);
        }
        Some((result, clifford))
    }
    fn charge(&mut self, cost: usize) -> Option<()> {
        self.work = self.work.checked_sub(cost)?;
        Some(())
    }
    fn push(&mut self, gate: Gate) -> Option<()> {
        (self.gates.len() < self.max_gates).then(|| self.gates.push(gate))
    }
    /// Emit a Clifford gate and move it out of everything that remains.
    fn emit(&mut self, gate: Gate) -> Option<()> {
        self.charge(1 + self.rotations.len() + 2 * self.frame.len())?;
        for (row, _) in &mut self.rotations {
            conjugate(row, gate);
        }
        for row in self.frame.iter_mut().flatten() {
            conjugate(row, gate);
        }
        self.push(gate)
    }
    /// Turn an axis on one wire into Z, or into X.
    fn turn(&mut self, qubit: usize, axis: Axis, to_z: bool) -> Option<()> {
        let phase = P::HALF;
        match (axis, to_z) {
            ((false, _), true) | ((_, false), false) => Some(()),
            ((true, true), true) => self.emit(Gate::XPhase { qubit, phase }),
            ((true, true), false) => self.emit(Gate::ZPhase { qubit, phase }),
            _ => self.emit(Gate::H(qubit)),
        }
    }
    fn entangle(&mut self, gate: Entangler) -> Option<()> {
        let [control, target] = gate.wires;
        self.turn(control, gate.axes[0], true)?;
        self.turn(target, gate.axes[1], false)?;
        self.emit(Gate::Cnot { control, target })
    }
    /// For each rotation of the window, the longest chain of anticommuting rotations
    /// before it. Rotations at depth zero can be applied next.
    fn depths(&mut self, window: usize) -> Option<Vec<usize>> {
        let size = window.min(self.rotations.len());
        self.charge(size.saturating_mul(size).saturating_mul(self.frame.len()))?;
        let mut depths = vec![0; size];
        for k in 0..size {
            for j in 0..k {
                if depths[j] >= depths[k] && self.rotations[k].0.anticommutes(&self.rotations[j].0)
                {
                    depths[k] = depths[j] + 1;
                }
            }
        }
        Some(depths)
    }
    /// Apply all rotations. Each entangling gate shortens one of the shortest applicable
    /// axes and is chosen by its effect on the window and on the remaining Clifford.
    fn apply_rotations(&mut self, window: usize) -> Option<()> {
        const UNIT: i64 = 1 << 20;
        while !self.rotations.is_empty() {
            let depths = self.depths(window)?;
            let front = || (0..depths.len()).filter(|&k| depths[k] == 0);
            // Commutation does not change under conjugation, so the depths stay valid
            // until a rotation is applied.
            loop {
                let supports: Vec<_> = front()
                    .map(|k| (support(&self.rotations[k].0), k))
                    .collect();
                let shortest = supports.iter().map(|(wires, _)| wires.len()).min()?;
                if shortest == 1 {
                    for (wires, k) in supports.iter().rev().filter(|(wires, _)| wires.len() == 1) {
                        self.apply_single(*k, wires[0])?;
                    }
                    break;
                }
                let mut best: Option<(i64, Entangler)> = None;
                for (wires, k) in supports.iter().filter(|(wires, _)| wires.len() == shortest) {
                    let choices = shortest * (shortest - 1) * 2;
                    self.charge(choices.saturating_mul(depths.len() + self.frame.len()))?;
                    for (i, j) in pairs(wires) {
                        let [p, q] = [i, j].map(|w| axis(&self.rotations[*k].0, w));
                        for a in AXES.into_iter().filter(|&a| a != p) {
                            let gate = Entangler {
                                wires: [i, j],
                                axes: [a, q],
                            };
                            let rows = self.rotations.iter().zip(&depths);
                            let near = rows
                                .map(|((row, _), &d)| (UNIT >> d.min(20)) * gate.weight_gain(row));
                            let far = self.frame.iter().map(|pair| gate.pair_gain(pair));
                            let score = near.sum::<i64>() + UNIT / 20 * far.sum::<i64>();
                            if best.is_none_or(|(old, _)| score > old) {
                                best = Some((score, gate));
                            }
                        }
                    }
                }
                self.entangle(best?.1)?;
            }
        }
        Some(())
    }
    /// Apply a rotation whose axis has one factor.
    fn apply_single(&mut self, k: usize, qubit: usize) -> Option<()> {
        if axis(&self.rotations[k].0, qubit) == (true, true) {
            self.turn(qubit, (true, true), true)?;
        }
        let (row, mut phase) = self.rotations.remove(k);
        if row.signed().negative {
            self.phase = self.phase.checked_add(phase).ok()?;
            phase = phase.negated();
        }
        self.push(if row.x[qubit] {
            Gate::XPhase { qubit, phase }
        } else {
            Gate::ZPhase { qubit, phase }
        })
    }
    /// Apply the remaining Clifford: bring the images of X and Z of every output to one
    /// wire, then fix the axes, signs, and order of wires.
    fn apply_clifford(&mut self) -> Option<()> {
        let n = self.frame.len();
        loop {
            let costs: Vec<_> = self.frame.iter().map(pair_cost).collect();
            let open = costs.iter().copied().filter(|&cost| cost > 3);
            let Some(least) = open.min() else { break };
            self.charge(n.saturating_mul(n).saturating_mul(9 * n))?;
            let mut best: Option<(i64, Entangler)> = None;
            for (i, j) in pairs(&(0..n).collect::<Vec<_>>()).filter(|(i, j)| i < j) {
                for a in AXES {
                    for b in AXES {
                        let gate = Entangler {
                            wires: [i, j],
                            axes: [a, b],
                        };
                        let mut score = 0;
                        let mut progress = false;
                        for (pair, &cost) in self.frame.iter().zip(&costs) {
                            let gain = gate.pair_gain(pair);
                            score += gain;
                            progress |= gain > 0 && cost == least;
                        }
                        if progress && best.is_none_or(|(old, _)| score > old) {
                            best = Some((score, gate));
                        }
                    }
                }
            }
            self.entangle(best?.1)?;
        }
        let mut wires = vec![];
        for k in 0..n {
            let qubit = *support(&self.frame[k][1]).first()?;
            self.turn(qubit, axis(&self.frame[k][1], qubit), true)?;
            // Now Z is the image of Z, so that of X is X or Y.
            self.turn(qubit, axis(&self.frame[k][0], qubit), false)?;
            let phase = P::ONE;
            let negative = [0, 1].map(|side| self.frame[k][side].signed().negative);
            if negative[0] {
                self.emit(Gate::ZPhase { qubit, phase })?;
            }
            if negative[1] {
                self.emit(Gate::XPhase { qubit, phase })?;
            }
            wires.push(qubit);
        }
        for k in 0..n {
            let from = wires[k];
            if from != k {
                for (control, target) in [(k, from), (from, k), (k, from)] {
                    self.push(Gate::Cnot { control, target })?;
                }
                for wire in &mut wires[k..] {
                    if *wire == k {
                        *wire = from;
                    }
                }
            }
        }
        Some(())
    }
}
fn pairs(wires: &[usize]) -> impl Iterator<Item = (usize, usize)> + '_ {
    let first = wires.iter();
    first.flat_map(move |&i| wires.iter().filter(move |&&j| j != i).map(move |&j| (i, j)))
}
/// The exact ratio of two programs that differ by a global scalar.
fn ratio(first: &Program, second: &Program) -> Result<(C, GlobalFactor)> {
    match check_equivalence(first, second, usize::MAX)? {
        Equivalence::Equal => Ok((C::ONE, GlobalFactor::ONE)),
        Equivalence::Proportional(scalar, factor) => Ok((scalar, factor)),
        _ => Err(Error::SemanticMismatch),
    }
}

/// Rewrite a program as rotations about Pauli axes and a final Clifford operator, and
/// synthesize both greedily. The result replaces the source only if it has fewer CNOT
/// gates, or as many and fewer gates. Phases are kept, so merge them before, for example
/// by `phase_teleportation`, and clean up by `optimize_local` afterwards.
///
/// See `docs/specifications/pauli-synthesis.md`. The gates between rotations are exact by construction. The two Clifford parts, without
/// rotations, are compared exactly at every width, which also fixes the global scalar.
pub fn synthesize_pauli_rotations(
    program: &Program,
    options: PauliSynthesisOptions,
) -> Result<PauliSynthesisReport> {
    let cnot_before = program.cnot_count();
    let rotations = program.gates().iter().filter(|gate| rotation(gate)).count();
    let mut report = PauliSynthesisReport {
        program: program.clone(),
        rotations,
        cnot_before,
        cnot_after: cnot_before,
        replaced: false,
        complete: false,
    };
    let attempt = || {
        let (mut synthesis, clifford) = Synthesis::new(program, &options)?;
        synthesis.apply_rotations(options.window.max(1))?;
        synthesis.apply_clifford()?;
        Some((synthesis, clifford))
    };
    let Some((synthesis, clifford)) = attempt() else {
        return Ok(report);
    };
    report.complete = true;
    let mut result = Program::new(program.qubits(), synthesis.gates, options.limits)?;
    let size = |p: &Program| (p.cnot_count(), p.gates().len());
    if size(&result) < size(program) {
        let kept = result
            .gates()
            .iter()
            .copied()
            .filter(|gate| !rotation(gate));
        let kept = Program::new(program.qubits(), kept.collect(), options.limits)?;
        let source = Program::new(program.qubits(), clifford, options.limits)?;
        let (scalar, factor) = ratio(&source, &kept)?;
        result.multiply_scalar(scalar)?;
        result.multiply_factor(factor)?;
        result.multiply_scalar(program.scalar())?;
        result.multiply_factor(program.factor())?;
        result.multiply_factor(GlobalFactor {
            sqrt2_power: 0,
            phase: synthesis.phase,
        })?;
        report.cnot_after = result.cnot_count();
        report.replaced = true;
        report.program = result;
    }
    Ok(report)
}
fn rotation(gate: &Gate) -> bool {
    match gate {
        Gate::ZPhase { phase, .. } | Gate::XPhase { phase, .. } => !is_clifford(*phase),
        _ => false,
    }
}

#[cfg(test)]
#[path = "../../tests/unit/pauli_synthesis.rs"]
mod tests;
