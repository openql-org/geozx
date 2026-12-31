// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Fixed-seed randomized comparisons. Diagrams are compared with an independent
//! state-vector simulator; transformations must preserve exact matrices without
//! relying on their own verification.
#[path = "common/random.rs"]
mod random;
use geozx::{
    circuit::Gate, diagram::*, extraction::*, graphlike::*, phase_gadget::*, program::*, qasm::*,
    rewrite::*, *,
};
use random::Random;
use std::f64::consts::PI;

impl Random {
    fn quarter_phase(&mut self) -> RationalPhase {
        RationalPhase::new(self.below(8) as i128, 4).unwrap()
    }
    fn angle(&mut self) -> RationalAngle {
        let denominator = [1, 2, 3, 4, 5, 7][self.below(6)];
        RationalAngle::new(self.below(25) as i128 - 12, denominator).unwrap()
    }
    fn local_edge(&mut self) -> EdgeKind {
        [EdgeKind::Plain, EdgeKind::Hadamard][self.below(2)]
    }
    fn distinct(&mut self, wires: &[usize], count: usize) -> Vec<usize> {
        let mut pool = wires.to_vec();
        (0..count)
            .map(|_| pool.remove(self.below(pool.len())))
            .collect()
    }
}
fn limits() -> EvaluationLimits {
    EvaluationLimits {
        max_edges: 4096,
        max_entries: 1 << 14,
        max_work: 200_000_000,
    }
}
fn exact(graph: &Graph) -> Matrix {
    evaluate(graph, limits()).unwrap()
}

type Amplitude = (f64, f64);
type Unitary = [Amplitude; 4];
const ZERO: Amplitude = (0., 0.);
const ONE: Amplitude = (1., 0.);
const X: Unitary = [ZERO, ONE, ONE, ZERO];
fn add(a: Amplitude, b: Amplitude) -> Amplitude {
    (a.0 + b.0, a.1 + b.1)
}
fn mul(a: Amplitude, b: Amplitude) -> Amplitude {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}
fn cis(angle: f64) -> Amplitude {
    (angle.cos(), angle.sin())
}
fn radians(angle: RationalAngle) -> f64 {
    PI * angle.numerator() as f64 / angle.denominator() as f64
}
fn half_turn(angle: RationalAngle) -> (f64, f64) {
    let half = radians(angle) / 2.;
    (half.cos(), half.sin())
}
fn rx(angle: RationalAngle) -> Unitary {
    let (c, s) = half_turn(angle);
    [(c, 0.), (0., -s), (0., -s), (c, 0.)]
}
fn ry(angle: RationalAngle) -> Unitary {
    let (c, s) = half_turn(angle);
    [(c, 0.), (-s, 0.), (s, 0.), (c, 0.)]
}
fn rz(angle: RationalAngle) -> Unitary {
    let half = radians(angle) / 2.;
    [cis(-half), ZERO, ZERO, cis(half)]
}
fn phase(angle: f64) -> Unitary {
    [ONE, ZERO, ZERO, cis(angle)]
}
fn u3(theta: RationalAngle, phi: f64, lambda: f64, gamma: f64) -> Unitary {
    let (c, s) = half_turn(theta);
    [(c, 0.), (-s, lambda), (s, phi), (c, phi + lambda)]
        .map(|(size, turn)| mul((size, 0.), cis(turn + gamma)))
}

/// Gate definitions applied to amplitudes. The first live wire is the most
/// significant index bit; wire IDs are never reused after projection.
struct Simulator {
    wires: Vec<usize>,
    next_wire: usize,
    amplitudes: Vec<Amplitude>,
}
impl Simulator {
    fn basis(qubits: usize, column: usize) -> Self {
        let mut amplitudes = vec![ZERO; 1 << qubits];
        amplitudes[column] = ONE;
        Self {
            wires: (0..qubits).collect(),
            next_wire: qubits,
            amplitudes,
        }
    }
    fn bit(&self, wire: usize) -> usize {
        let position = self.wires.iter().position(|&w| w == wire).unwrap();
        1 << (self.wires.len() - 1 - position)
    }
    fn unitary(&mut self, controls: &[usize], target: usize, m: Unitary) {
        let control_bits: usize = controls.iter().map(|&q| self.bit(q)).sum();
        let bit = self.bit(target);
        for i in 0..self.amplitudes.len() {
            if i & bit == 0 && i & control_bits == control_bits {
                let (a, b) = (self.amplitudes[i], self.amplitudes[i | bit]);
                self.amplitudes[i] = add(mul(m[0], a), mul(m[1], b));
                self.amplitudes[i | bit] = add(mul(m[2], a), mul(m[3], b));
            }
        }
    }
    fn swap(&mut self, controls: &[usize], a: usize, b: usize) {
        let control_bits: usize = controls.iter().map(|&q| self.bit(q)).sum();
        let (a, b) = (self.bit(a), self.bit(b));
        for i in 0..self.amplitudes.len() {
            if i & control_bits == control_bits && i & a != 0 && i & b == 0 {
                self.amplitudes.swap(i, i ^ a ^ b);
            }
        }
    }
    fn apply(&mut self, operation: &Operation) {
        let h = 0.5f64.sqrt();
        let hadamard = [(h, 0.), (h, 0.), (h, 0.), (-h, 0.)];
        match operation.clone() {
            Operation::Gate(Gate::H(q)) => self.unitary(&[], q, hadamard),
            Operation::Gate(Gate::ZPhase { qubit, phase: p }) => {
                let angle = PI * p.numerator() as f64 / p.denominator() as f64;
                self.unitary(&[], qubit, phase(angle));
            }
            Operation::Gate(Gate::XPhase { qubit, phase: p }) => {
                // (I+X)/2 + exp(i*angle)*(I-X)/2.
                let turn = cis(PI * p.numerator() as f64 / p.denominator() as f64);
                let same = ((1. + turn.0) / 2., turn.1 / 2.);
                let flip = ((1. - turn.0) / 2., -turn.1 / 2.);
                self.unitary(&[], qubit, [same, flip, flip, same]);
            }
            Operation::Gate(Gate::Cnot { control, target }) => self.unitary(&[control], target, X),
            Operation::Y(q) => self.unitary(&[], q, [ZERO, (0., -1.), (0., 1.), ZERO]),
            Operation::Cz(a, b) => self.unitary(&[a], b, [ONE, ZERO, ZERO, (-1., 0.)]),
            Operation::Swap(a, b) => self.swap(&[], a, b),
            Operation::Rx { qubit, angle } => self.unitary(&[], qubit, rx(angle)),
            Operation::Ry { qubit, angle } => self.unitary(&[], qubit, ry(angle)),
            Operation::Rz { qubit, angle } => self.unitary(&[], qubit, rz(angle)),
            Operation::U3 {
                qubit,
                theta,
                phi,
                lambda,
            } => self.unitary(&[], qubit, u3(theta, radians(phi), radians(lambda), 0.)),
            Operation::Crx {
                control,
                target,
                angle,
            } => self.unitary(&[control], target, rx(angle)),
            Operation::Cry {
                control,
                target,
                angle,
            } => self.unitary(&[control], target, ry(angle)),
            Operation::Crz {
                control,
                target,
                angle,
            } => self.unitary(&[control], target, rz(angle)),
            Operation::ControlledU {
                control,
                target,
                theta,
                phi,
                lambda,
                gamma,
            } => self.unitary(
                &[control],
                target,
                u3(theta, radians(phi), radians(lambda), radians(gamma)),
            ),
            Operation::Rxx { a, b, angle } => {
                let flip = self.bit(a) | self.bit(b);
                let (c, s) = half_turn(angle);
                let old = self.amplitudes.clone();
                for (i, value) in self.amplitudes.iter_mut().enumerate() {
                    *value = add(mul((c, 0.), old[i]), mul((0., -s), old[i ^ flip]));
                }
            }
            Operation::Rzz { a, b, angle } => {
                let pair = self.bit(a) | self.bit(b);
                let half = radians(angle) / 2.;
                for (i, value) in self.amplitudes.iter_mut().enumerate() {
                    let odd = (i & pair).count_ones() % 2 == 1;
                    *value = mul(*value, cis(if odd { half } else { -half }));
                }
            }
            Operation::ControlledSwap { control, a, b } => self.swap(&[control], a, b),
            Operation::ControlledX { controls, target } => self.unitary(&controls, target, X),
            Operation::ControlledPhase {
                controls,
                target,
                angle,
            } => self.unitary(&controls, target, phase(radians(angle))),
            Operation::PrepareZero(_) => {
                self.wires.push(self.next_wire);
                self.next_wire += 1;
                self.amplitudes = self.amplitudes.iter().flat_map(|&a| [a, ZERO]).collect();
            }
            Operation::ProjectZero(q) => {
                let bit = self.bit(q);
                let mut index = 0..;
                self.amplitudes
                    .retain(|_| index.next().is_some_and(|i: usize| i & bit == 0));
                self.wires.retain(|&wire| wire != q);
            }
            other => panic!("no definition for {other:?}"),
        }
    }
}
const OPERATION_KINDS: usize = 21;
/// None when too few or too many wires are live for the selected operation.
fn operation(kind: usize, r: &mut Random, wires: &[usize], site: SiteId) -> Option<Operation> {
    let arity = match kind {
        0..=7 => 1,
        8..=16 => 2,
        17 => 3,
        18 | 19 => 1 + r.below(wires.len()),
        _ => 0,
    };
    if arity > wires.len() {
        return None;
    }
    let q = r.distinct(wires, arity);
    let angle = r.angle();
    let one = |f: fn(usize, RationalAngle) -> Operation| f(q[0], angle);
    Some(match kind {
        0 => Gate::H(q[0]).into(),
        1 => Gate::ZPhase {
            qubit: q[0],
            phase: r.quarter_phase(),
        }
        .into(),
        2 => Gate::XPhase {
            qubit: q[0],
            phase: r.quarter_phase(),
        }
        .into(),
        3 => Operation::Y(q[0]),
        4 => one(|qubit, angle| Operation::Rx { qubit, angle }),
        5 => one(|qubit, angle| Operation::Ry { qubit, angle }),
        6 => one(|qubit, angle| Operation::Rz { qubit, angle }),
        7 => Operation::U3 {
            qubit: q[0],
            theta: angle,
            phi: r.angle(),
            lambda: r.angle(),
        },
        8 => Gate::Cnot {
            control: q[0],
            target: q[1],
        }
        .into(),
        9 => Operation::Cz(q[0], q[1]),
        10 => Operation::Swap(q[0], q[1]),
        11 => Operation::Crx {
            control: q[0],
            target: q[1],
            angle,
        },
        12 => Operation::Cry {
            control: q[0],
            target: q[1],
            angle,
        },
        13 => Operation::Crz {
            control: q[0],
            target: q[1],
            angle,
        },
        14 => Operation::ControlledU {
            control: q[0],
            target: q[1],
            theta: angle,
            phi: r.angle(),
            lambda: r.angle(),
            gamma: r.angle(),
        },
        15 => Operation::Rxx {
            a: q[0],
            b: q[1],
            angle,
        },
        16 => Operation::Rzz {
            a: q[0],
            b: q[1],
            angle,
        },
        17 => Operation::ControlledSwap {
            control: q[0],
            a: q[1],
            b: q[2],
        },
        18 => Operation::ControlledX {
            controls: q[1..].to_vec(),
            target: q[0],
        },
        19 => Operation::ControlledPhase {
            controls: q[1..].to_vec(),
            target: q[0],
            angle,
        },
        _ if wires.len() < 4 && r.below(2) == 0 => Operation::PrepareZero(site),
        _ if wires.len() > 1 => Operation::ProjectZero(wires[r.below(wires.len())]),
        _ => return None,
    })
}
#[test]
fn random_diagrams_match_an_independent_state_vector_simulator() {
    let mut used = [0usize; OPERATION_KINDS];
    for seed in 0..200 {
        let mut r = Random(seed);
        let qubits = 1 + r.below(3);
        let space = EuclideanSpace::new(0);
        let site = space.standard_site().unwrap();
        let mut builder =
            DiagramBuilder::new(space, vec![site; qubits], DiagramLimits::default()).unwrap();
        let mut columns: Vec<_> = (0..1 << qubits)
            .map(|column| Simulator::basis(qubits, column))
            .collect();
        for _ in 0..1 + r.below(9) {
            let kind = r.below(OPERATION_KINDS);
            let Some(operation) = operation(kind, &mut r, &columns[0].wires, site) else {
                continue;
            };
            used[kind] += 1;
            for column in &mut columns {
                column.apply(&operation);
            }
            builder.append(operation).unwrap();
        }
        let diagram = builder.finish();
        diagram.unscaled_graph().validate().unwrap();
        assert_eq!(diagram.output_qubits(), columns[0].wires, "seed {seed}");
        let matrix = diagram.evaluate_complex(limits()).unwrap();
        for (column, expected) in columns.iter().enumerate() {
            for (row, &(re, im)) in expected.amplitudes.iter().enumerate() {
                let actual = matrix.get(row, column).unwrap();
                assert!(
                    (actual.re - re).abs() < 1e-10 && (actual.im - im).abs() < 1e-10,
                    "seed {seed} at ({row},{column}): {actual:?} versus ({re},{im})"
                );
            }
        }
    }
    assert!(used.iter().all(|&count| count > 0), "unused kind: {used:?}");
}

fn random_program(r: &mut Random) -> Program {
    let qubits = 1 + r.below(3);
    let gates = (0..1 + r.below(16))
        .map(|_| {
            let qubit = r.below(qubits);
            match r.below(8) {
                0 => Gate::H(qubit),
                1 => Gate::XPhase {
                    qubit,
                    phase: r.quarter_phase(),
                },
                2..=4 => Gate::ZPhase {
                    qubit,
                    phase: r.quarter_phase(),
                },
                _ if qubits > 1 => Gate::Cnot {
                    control: qubit,
                    target: (qubit + 1 + r.below(qubits - 1)) % qubits,
                },
                _ => Gate::H(qubit),
            }
        })
        .collect();
    Program::new(qubits, gates, ProgramLimits::default()).unwrap()
}
#[test]
fn random_circuits_keep_their_exact_matrix_through_every_transformation() {
    let unverified = Verification::NotRequested;
    let mut applied = 0;
    for seed in 0..60 {
        let program = random_program(&mut Random(seed));
        let graph = program.to_graph().unwrap();
        let expected = exact(&graph);

        let text = write_qasm2(&program, QasmLimits::default()).unwrap();
        let parsed = read_qasm2(&text, QasmLimits::default()).unwrap();
        assert_eq!(
            exact(&parsed.to_graph().unwrap()),
            expected,
            "QASM, seed {seed}"
        );

        for policy in [
            PhaseOptimizationPolicy::NonIncreasingCnot,
            PhaseOptimizationPolicy::TCountThenCnot,
            PhaseOptimizationPolicy::Always,
        ] {
            let report = optimize_phase_blocks(
                &program,
                PhaseOptimizationOptions {
                    policy,
                    verification: unverified,
                    ..PhaseOptimizationOptions::default()
                },
            )
            .unwrap();
            let optimized = exact(&report.program.to_graph().unwrap());
            assert_eq!(optimized, expected, "{policy:?}, seed {seed}");
            if policy == PhaseOptimizationPolicy::NonIncreasingCnot {
                assert!(report.cnot_count_after <= report.cnot_count_before);
            }
            applied += usize::from(report.decision == PhaseOptimizationDecision::Applied);
        }

        let mut reduced = normalize(&graph, GraphLikeLimits::default(), unverified).unwrap();
        assert_eq!(exact(reduced.graph()), expected, "normalize, seed {seed}");
        reduced.reduce(1000, unverified).unwrap();
        assert_eq!(exact(reduced.graph()), expected, "reduce, seed {seed}");
        let circuit = extract(
            &reduced,
            ExtractionOptions {
                verification: unverified,
                ..ExtractionOptions::default()
            },
        )
        .unwrap_or_else(|error| panic!("extract, seed {seed}: {error}"));
        assert_eq!(
            exact(&circuit.to_graph().unwrap()),
            expected,
            "extract, seed {seed}"
        );
    }
    assert!(applied > 0);
}

/// Up to four spiders with loops, parallel edges, scalar components, and an
/// arbitrary split of up to three boundaries into inputs and outputs.
fn random_multigraph(r: &mut Random) -> Graph {
    let mut graph = Graph::default();
    let site = graph.space().standard_site().unwrap();
    let spiders: Vec<_> = (0..1 + r.below(4))
        .map(|_| {
            let kind = [NodeKind::ZSpider, NodeKind::XSpider][r.below(2)];
            graph.add_node(kind, site, Some(r.quarter_phase())).unwrap()
        })
        .collect();
    for _ in 0..r.below(5) {
        let ends = [0; 2].map(|_| spiders[r.below(spiders.len())]);
        graph.add_edge(ends[0], ends[1], r.local_edge()).unwrap();
    }
    let boundaries: Vec<_> = (0..r.below(4))
        .map(|_| {
            let boundary = graph.add_node(NodeKind::Boundary, site, None).unwrap();
            let spider = spiders[r.below(spiders.len())];
            graph.add_edge(boundary, spider, r.local_edge()).unwrap();
            boundary
        })
        .collect();
    let (inputs, outputs) = boundaries.split_at(r.below(boundaries.len() + 1));
    graph
        .set_boundaries(inputs.to_vec(), outputs.to_vec())
        .unwrap();
    graph
}
#[test]
fn random_multigraphs_match_reference_enumeration_and_survive_rewriting() {
    let unverified = Verification::NotRequested;
    for seed in 0..120 {
        let graph = random_multigraph(&mut Random(seed));
        let expected = evaluate_reference(&graph, limits()).unwrap();
        assert_eq!(exact(&graph), expected, "evaluate, seed {seed}");
        let mut simplified = graph.clone();
        simplify(&mut simplified, &RuleId::ALL, 200, unverified).unwrap();
        assert_eq!(exact(&simplified), expected, "simplify, seed {seed}");
        let mut reduced = normalize(&graph, GraphLikeLimits::default(), unverified).unwrap();
        assert_eq!(exact(reduced.graph()), expected, "normalize, seed {seed}");
        reduced.reduce(200, unverified).unwrap();
        assert_eq!(exact(reduced.graph()), expected, "reduce, seed {seed}");
    }
}

/// One rule pattern attached to a random context. Hopf and bialgebra require
/// phase-free spiders in exact shapes that unstructured graphs rarely contain.
fn graph_with_pattern(r: &mut Random) -> Graph {
    use NodeKind::{Hadamard, XSpider, ZSpider};
    let mut graph = Graph::default();
    let site = graph.space().standard_site().unwrap();
    let context: Vec<_> = (0..1 + r.below(2))
        .map(|_| {
            let kind = [ZSpider, XSpider][r.below(2)];
            graph.add_node(kind, site, Some(r.quarter_phase())).unwrap()
        })
        .collect();
    for _ in 0..r.below(3) {
        let ends = [0; 2].map(|_| context[r.below(context.len())]);
        graph.add_edge(ends[0], ends[1], r.local_edge()).unwrap();
    }
    let (kinds, edges): (&[NodeKind], &[[usize; 2]]) = match r.below(4) {
        0 => (&[ZSpider, XSpider], &[[0, 1], [1, 0]]),
        1 => (
            &[ZSpider, ZSpider, XSpider, XSpider],
            &[[0, 2], [0, 3], [1, 2], [3, 1]],
        ),
        2 => (&[ZSpider, XSpider], &[[0, 1]]),
        _ => (&[Hadamard, Hadamard], &[[0, 1]]),
    };
    let pattern: Vec<_> = kinds
        .iter()
        .map(|&kind| {
            let phase = (kind != Hadamard).then_some(RationalPhase::ZERO);
            graph.add_node(kind, site, phase).unwrap()
        })
        .collect();
    for &[a, b] in edges {
        graph
            .add_edge(pattern[a], pattern[b], EdgeKind::Plain)
            .unwrap();
    }
    let mut boundaries = vec![];
    for &node in &pattern {
        let other = if r.below(2) == 0 {
            context[r.below(context.len())]
        } else {
            let boundary = graph.add_node(NodeKind::Boundary, site, None).unwrap();
            boundaries.push(boundary);
            boundary
        };
        graph.add_edge(node, other, r.local_edge()).unwrap();
    }
    let (inputs, outputs) = boundaries.split_at(r.below(boundaries.len() + 1));
    graph
        .set_boundaries(inputs.to_vec(), outputs.to_vec())
        .unwrap();
    graph
}
#[test]
fn every_local_rule_preserves_random_contexts_when_applied_directly() {
    let mut applied = [0usize; RuleId::ZX.len()];
    for seed in 0..200 {
        let graph = graph_with_pattern(&mut Random(seed));
        let expected = exact(&graph);
        for (rule, count) in RuleId::ZX.into_iter().zip(&mut applied) {
            for candidate in find_matches(&graph, rule).unwrap() {
                let mut rewritten = graph.clone();
                apply(&mut rewritten, &candidate, Verification::NotRequested).unwrap();
                assert_eq!(exact(&rewritten), expected, "{rule:?}, seed {seed}");
                *count += 1;
            }
        }
    }
    assert!(
        applied.iter().all(|&count| count >= 10),
        "rarely exercised rule: {applied:?}"
    );
}
