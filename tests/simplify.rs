// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
#[path = "common/random.rs"]
mod random;
use geozx::{
    Cyclotomic8 as C, RationalPhase as P,
    circuit::Gate,
    graphlike::GraphLike,
    program::{Program, ProgramLimits},
    rewrite::{SemanticVerification, StopReason, Verification},
    simplify::*,
    *,
};
use random::Random;
use std::collections::{BTreeMap, BTreeSet};

fn p(n: i128, d: i128) -> P {
    P::new(n, d).unwrap()
}
/// Spiders with the given phases; the first `outputs` carry ordered output boundaries.
fn build(phases: &[P], edges: &[(usize, usize)], outputs: usize) -> (GraphLike, Vec<NodeId>) {
    let mut g = Graph::default();
    let site = g.space().standard_site().unwrap();
    let mut add = |kind, phase| g.add_node(kind, site, phase).unwrap();
    let ids: Vec<_> = phases
        .iter()
        .map(|&x| add(NodeKind::ZSpider, Some(x)))
        .collect();
    let boundary: Vec<_> = (0..outputs)
        .map(|_| add(NodeKind::Boundary, None))
        .collect();
    for &(a, b) in edges {
        g.add_edge(ids[a], ids[b], EdgeKind::Hadamard).unwrap();
    }
    for (&b, &id) in boundary.iter().zip(&ids) {
        g.add_edge(b, id, EdgeKind::Plain).unwrap();
    }
    g.set_boundaries(vec![], boundary).unwrap();
    (GraphLike::new(g).unwrap(), ids)
}
/// Definition of the state: sum one bit per spider, with sign (-1)^(ab) and
/// 1/sqrt(2) per H edge. This uses neither contraction nor a rewrite.
fn amplitudes(graph: &GraphLike) -> Vec<C> {
    let g = graph.graph();
    let spiders: Vec<_> = g
        .nodes()
        .filter_map(|(id, n)| Some((id, n.phase?)))
        .collect();
    let index: BTreeMap<_, _> = spiders.iter().enumerate().map(|(i, s)| (s.0, i)).collect();
    let mut links = vec![];
    let mut attached = BTreeMap::new();
    for (_, e) in g.edges() {
        match e.endpoints.map(|v| index.get(&v).copied()) {
            [Some(a), Some(b)] => links.push((a, b)),
            [a, b] => {
                let outside = e.endpoints[usize::from(a.is_some())];
                attached.insert(outside, a.or(b).unwrap());
            }
        }
    }
    let outputs: Vec<_> = g.outputs().iter().map(|b| attached[b]).collect();
    let mut counts = vec![[0i128; 8]; 1 << outputs.len()];
    for bits in 0usize..1 << spiders.len() {
        let on = |i: usize| bits >> i & 1 == 1;
        let mut turn = 4 * links.iter().filter(|&&(a, b)| on(a) && on(b)).count() as i128;
        for (i, (_, x)) in spiders.iter().enumerate() {
            turn += if on(i) {
                x.numerator() * 4 / x.denominator()
            } else {
                0
            };
        }
        let row = outputs.iter().fold(0, |r, &i| 2 * r + usize::from(on(i)));
        counts[row][turn.rem_euclid(8) as usize] += 1;
    }
    let mut scale = g.scalar();
    for _ in &links {
        scale = scale.checked_mul(C::inv_sqrt_two()).unwrap();
    }
    let scale = scale
        .checked_mul(g.factor().to_cyclotomic8().unwrap())
        .unwrap();
    let total = |row: &[i128; 8]| {
        (0..8).fold(C::ZERO, |sum, k| {
            let term = C::omega(k as u8).checked_mul(C::integer(row[k])).unwrap();
            sum.checked_add(term).unwrap()
        })
    };
    let sums = counts.iter().map(total);
    sums.map(|sum| sum.checked_mul(scale).unwrap()).collect()
}

fn options(level: Level) -> SimplifyOptions {
    SimplifyOptions {
        level,
        verification: Verification::NotRequested,
        ..Default::default()
    }
}
fn exact() -> Verification {
    Verification::Exact(EvaluationLimits {
        max_edges: 4096,
        max_entries: 1 << 18,
        max_work: 50_000_000,
    })
}
fn random_graph(random: &mut Random, n: usize, outputs: usize) -> GraphLike {
    // Favor Pauli phases, which make gadget rules applicable.
    let phases: Vec<_> = (0..n)
        .map(|_| p([0, 4, 0, 1, 3, 5, 7, 2][random.below(8)], 4))
        .collect();
    let mut edges = vec![];
    for a in 0..n {
        for b in a + 1..n {
            if random.below(3) == 0 {
                edges.push((a, b));
            }
        }
    }
    build(&phases, &edges, outputs).0
}
fn random_program(random: &mut Random, n: usize, length: usize) -> Program {
    let gates = (0..length)
        .map(|_| {
            let q = random.below(n);
            let phase = p(1 + random.below(7) as i128, 4);
            match random.below(6) {
                0 | 1 => Gate::H(q),
                2 | 3 if n > 1 => Gate::Cnot {
                    control: q,
                    target: (q + 1 + random.below(n - 1)) % n,
                },
                4 => Gate::XPhase { qubit: q, phase },
                _ => Gate::ZPhase { qubit: q, phase },
            }
        })
        .collect();
    Program::new(n, gates, ProgramLimits::default()).unwrap()
}

#[test]
fn random_open_graphs_keep_their_defining_sums() {
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    let mut seen = BTreeSet::new();
    for case in 0..2400 {
        let n = 2 + case % 7;
        let source = random_graph(&mut random, n, (case % 4).min(n));
        let level = [Level::Interior, Level::Clifford, Level::Full, Level::Full][case / 7 % 4];
        let report = simplify(source.graph(), options(level)).unwrap();
        assert_eq!(amplitudes(&source), amplitudes(&report.graph), "{case}");
        assert_eq!(report.stop, StopReason::NoMatch);
        assert!(report.non_clifford_after <= report.non_clifford_before);
        seen.extend(report.rules.keys().copied());
    }
    let all = [
        Rule::Isolated,
        Rule::LocalComplement,
        Rule::Pivot,
        Rule::Identity,
        Rule::AxelSign,
        Rule::Absorb,
        Rule::Fusion,
        Rule::PivotGadget,
        Rule::PivotBoundary,
    ];
    assert_eq!(seen, BTreeSet::from(all));
}
#[test]
fn gadgets_with_equal_support_fuse_or_cancel() {
    // Axels 2 and 4 both compute x0 xor x1; leaves 3 and 5 carry the phases.
    let edges = [(0, 2), (1, 2), (2, 3), (0, 4), (1, 4), (4, 5)];
    for second in [p(1, 4), p(3, 4), p(5, 4)] {
        let zero = P::ZERO;
        let phases = [p(1, 4), p(1, 4), zero, p(3, 4), zero, second];
        let (source, _) = build(&phases, &edges, 2);
        let report = simplify(source.graph(), options(Level::Full)).unwrap();
        assert_eq!(amplitudes(&report.graph), amplitudes(&source));
        assert_eq!(report.rules.get(&Rule::Fusion), Some(&1));
        assert!(report.non_clifford_after <= 2);
    }
}
#[test]
fn general_diagrams_match_direct_contraction() {
    // Contraction evaluates every node kind, self-loops, and parallel edges directly.
    let mut random = Random(0x0bad_cafe_1234_5678);
    for _ in 0..200 {
        let mut g = Graph::default();
        let site = g.space().standard_site().unwrap();
        let n = 1 + random.below(4);
        let ids: Vec<_> = (0..n)
            .map(|_| {
                let phase = Some(p(random.below(8) as i128, 4));
                let kind = [NodeKind::ZSpider, NodeKind::XSpider][random.below(2)];
                g.add_node(kind, site, phase).unwrap()
            })
            .collect();
        let kinds = [EdgeKind::Plain, EdgeKind::Hadamard];
        for _ in 0..random.below(6) {
            let ends = [random.below(n), random.below(n)].map(|k| ids[k]);
            if random.below(4) == 0 {
                let h = g.add_node(NodeKind::Hadamard, site, None).unwrap();
                for end in ends {
                    g.add_edge(end, h, kinds[random.below(2)]).unwrap();
                }
            } else {
                g.add_edge(ends[0], ends[1], kinds[random.below(2)])
                    .unwrap();
            }
        }
        let mut sides = [vec![], vec![]];
        for side in &mut sides {
            for _ in 0..random.below(2) {
                let b = g.add_node(NodeKind::Boundary, site, None).unwrap();
                let end = ids[random.below(n)];
                g.add_edge(b, end, kinds[random.below(2)]).unwrap();
                side.push(b);
            }
        }
        // A wire that joins two boundaries directly.
        let wire = [0, 1].map(|_| g.add_node(NodeKind::Boundary, site, None).unwrap());
        g.add_edge(wire[0], wire[1], kinds[random.below(2)])
            .unwrap();
        let [mut inputs, outputs] = sides;
        inputs.extend(wire);
        g.set_boundaries(inputs, outputs).unwrap();
        g.multiply_scalar(C::new([1, 0, 2, -1], 1)).unwrap();
        for level in [Level::Interior, Level::Clifford, Level::Full] {
            let options = SimplifyOptions {
                verification: exact(),
                ..options(level)
            };
            let report = simplify(&g, options).unwrap();
            assert_eq!(report.semantics, SemanticVerification::Exact);
        }
    }
}
#[test]
fn simplified_programs_extract_exactly() {
    let mut random = Random(0x0123_4567_89ab_cdef);
    for case in 0..180 {
        let n = 1 + case % 3;
        let mut source = random_program(&mut random, n, 4 + case % 23);
        source.multiply_scalar(C::new([1, 2, 0, -1], 1)).unwrap();
        for level in [Level::Interior, Level::Clifford, Level::Full] {
            let options = SimplifyOptions {
                verification: exact(),
                ..options(level)
            };
            let result = resynthesize(&source, ProgramLimits::default(), options);
            assert!(result.is_ok(), "{case} {level:?} {result:?}");
        }
    }
}
#[test]
fn equivalence_distinguishes_equality_phase_and_no_decision() {
    let limits = ProgramLimits::default();
    let mut random = Random(0x7777_1234_4321_9999);
    let work = 1_000_000;
    for case in 0..60 {
        let a = random_program(&mut random, 1 + case % 4, 30);
        assert_eq!(check_equivalence(&a, &a, work), Ok(Equivalence::Equal));
        let mut b = a.clone();
        b.multiply_factor(GlobalFactor {
            sqrt2_power: 0,
            phase: p(1, 3),
        })
        .unwrap();
        let inverse = GlobalFactor {
            sqrt2_power: 0,
            phase: p(5, 3),
        };
        let expected = Equivalence::Proportional(C::ONE, inverse);
        assert_eq!(check_equivalence(&a, &b, work), Ok(expected));
        let mut gates = a.gates().to_vec();
        gates.push(Gate::ZPhase {
            qubit: 0,
            phase: p(1, 4),
        });
        let c = Program::new(a.qubits(), gates, limits).unwrap();
        assert_eq!(check_equivalence(&a, &c, work), Ok(Equivalence::Undecided));
        let mut gates = a.gates().to_vec();
        // The adjoint of d after a is then exactly H on wire 0.
        gates.insert(0, Gate::H(0));
        let d = Program::new(a.qubits(), gates, limits).unwrap();
        assert_eq!(check_equivalence(&a, &d, work), Ok(Equivalence::Different));
    }
    let empty = |n| Program::new(n, vec![], limits).unwrap();
    let wide = check_equivalence(&empty(1), &empty(2), work);
    assert_eq!(wide, Err(Error::BoundaryTypeMismatch));
    for scalar in [C::ZERO, C::integer(3)] {
        let mut scaled = empty(1);
        scaled.multiply_scalar(scalar).unwrap();
        let result = check_equivalence(&empty(1), &scaled, work);
        assert_eq!(result, Ok(Equivalence::Undecided));
    }
    let mut zero = empty(1);
    zero.multiply_scalar(C::ZERO).unwrap();
    let result = check_equivalence(&zero, &empty(1), work);
    assert_eq!(result, Ok(Equivalence::Undecided));
}
#[test]
fn decomposed_amplitudes_match_matrices_and_closed_sums() {
    let mut random = Random(0x5555_aaaa_1357_2468);
    let limits = DecompositionLimits::default();
    for case in 0..40 {
        let n = 1 + case % 3;
        let source = random_program(&mut random, n, 10 + case);
        let graph = source.to_diagram(Default::default()).unwrap();
        let matrix = graph
            .evaluate(EvaluationLimits {
                max_edges: 4096,
                max_work: 50_000_000,
                ..Default::default()
            })
            .unwrap();
        let bits = |k: usize| {
            (0..n)
                .map(|q| k >> (n - 1 - q) & 1 == 1)
                .collect::<Vec<_>>()
        };
        for col in 0..1 << n {
            for row in 0..1 << n {
                let report = amplitude(&source, &bits(col), &bits(row), limits).unwrap();
                assert_eq!(Some(report.value), matrix.get(row, col));
            }
        }
    }
    for case in 0..300 {
        let closed = random_graph(&mut random, 1 + case % 9, 0);
        let report = evaluate_closed(closed.graph(), limits).unwrap();
        assert_eq!(vec![report.value], amplitudes(&closed));
    }
}
#[test]
fn limits_and_shapes_are_checked() {
    let mut random = Random(0x2222_3333_4444_5555);
    let source = random_graph(&mut random, 7, 2);
    let full = simplify(source.graph(), options(Level::Full)).unwrap();
    let run = |max_steps, max_work| {
        let options = SimplifyOptions {
            max_steps,
            max_work,
            ..options(Level::Full)
        };
        simplify(source.graph(), options)
    };
    let steps: usize = full.rules.values().sum();
    assert!(steps > 1);
    let tight = run(steps, full.work_consumed).unwrap();
    assert_eq!((tight.graph, tight.stop), (full.graph, StopReason::NoMatch));
    for work in 0..full.work_consumed {
        assert_eq!(
            run(steps, work).unwrap_err(),
            Error::GraphLikeLimit(Some("max_work"))
        );
    }
    for limit in 0..steps {
        let prefix = run(limit, 1_000_000).unwrap();
        assert_eq!(prefix.stop, StopReason::StepLimit);
        assert_eq!(prefix.rules.values().sum::<usize>(), limit);
        assert_eq!(amplitudes(&prefix.graph), amplitudes(&source));
    }
    let limits = ProgramLimits::default();
    let shape = Err(Error::BoundaryTypeMismatch);
    let stalled = |g: &Graph| extract_program(g, limits, 1_000_000, Verification::NotRequested);
    assert_eq!(stalled(source.graph()), shape);
    let decomposition = DecompositionLimits::default();
    let open = evaluate_closed(source.graph(), decomposition).map(|_| ());
    assert_eq!(open, Err(Error::BoundaryTypeMismatch));
    let program = random_program(&mut random, 2, 40);
    let wrong = amplitude(&program, &[false], &[false; 2], decomposition).map(|_| ());
    assert_eq!(wrong, Err(Error::BoundaryTypeMismatch));
    let none = DecompositionLimits {
        max_terms: 0,
        ..decomposition
    };
    let result = amplitude(&program, &[false; 2], &[false; 2], none).map(|_| ());
    assert_eq!(result, Err(Error::EvaluationLimit(Some("max_terms"))));
}
#[test]
fn cat_decompositions_match_closed_sums_and_beat_pairs() {
    let limits = DecompositionLimits::default();
    for n in 3..=6 {
        for axel in 0..2 {
            for shift in 0..4 {
                // The first spider is the Pauli center of n odd multiples of pi/4.
                let mut phases = vec![p(axel, 1)];
                phases.extend((0..n).map(|k| p((1 + 2 * (k * shift % 4)) as i128, 4)));
                let mut edges: Vec<_> = (1..=n).map(|k| (0, k)).collect();
                // Extra spiders keep the simplifier from removing the center.
                for k in 1..n {
                    edges.push((k, k + 1));
                }
                let (g, _) = build(&phases, &edges, 0);
                let report = evaluate_closed(g.graph(), limits).unwrap();
                assert_eq!(vec![report.value], amplitudes(&g), "{n} {axel} {shift}");
            }
        }
    }
    // Dense graph states have no Pauli spider, which requires inserted gadgets.
    let mut random = Random(0x1357_2468_9abc_def0);
    for n in 5..=12 {
        let phases: Vec<_> = (0..n)
            .map(|_| p(1 + 2 * random.below(4) as i128, 4))
            .collect();
        let mut edges = vec![];
        for a in 0..n {
            edges.extend((0..a).filter(|_| random.below(2) == 0).map(|b| (a, b)));
        }
        let (g, _) = build(&phases, &edges, 0);
        let report = evaluate_closed(g.graph(), limits).unwrap();
        assert_eq!(vec![report.value], amplitudes(&g));
        // The complete binary tree of the pair rule has 2^(n/2 + 1) - 1 terms.
        if n > 8 {
            assert!(report.terms < 1 << (n / 2 + 1), "{n} {}", report.terms);
        }
    }
}
#[test]
fn unsupported_diagrams_and_extraction_failures_are_typed() {
    let limits = ProgramLimits::default();
    let none = Verification::NotRequested;
    let extract = |g: &Graph| extract_program(g, limits, 1_000_000, none);
    let zero = Some(P::ZERO);
    // One input and one output for each pair of lists, joined to spiders by H edges.
    let diagram = |spiders: &[P], inputs: &[&[usize]], outputs: &[&[usize]]| {
        let mut g = Graph::default();
        let site = g.space().standard_site().unwrap();
        let mut add = |kind, phase| g.add_node(kind, site, phase).unwrap();
        let ids: Vec<_> = spiders
            .iter()
            .map(|&x| add(NodeKind::ZSpider, Some(x)))
            .collect();
        let mut ends = |lists: &[&[usize]]| {
            let mut boundaries = vec![];
            for list in lists {
                let end = add(NodeKind::ZSpider, zero);
                boundaries.push((add(NodeKind::Boundary, None), end, list.to_vec()));
            }
            boundaries
        };
        let (inputs, outputs) = (ends(inputs), ends(outputs));
        for (boundary, end, list) in inputs.iter().chain(&outputs) {
            g.add_edge(*boundary, *end, EdgeKind::Plain).unwrap();
            for &k in list {
                g.add_edge(*end, ids[k], EdgeKind::Hadamard).unwrap();
            }
        }
        let ids = |list: &[(NodeId, NodeId, Vec<usize>)]| list.iter().map(|b| b.0).collect();
        g.set_boundaries(ids(&inputs), ids(&outputs)).unwrap();
        g
    };
    let t = p(1, 4);
    for (name, g) in [
        ("a disconnected projector", diagram(&[], &[&[]], &[&[]])),
        (
            "two outputs copied from one spider",
            diagram(&[t], &[&[0], &[]], &[&[0], &[0]]),
        ),
        (
            "equal rows",
            diagram(&[t, t], &[&[0], &[1]], &[&[0, 1], &[0, 1]]),
        ),
        (
            "two inputs on one spider",
            diagram(&[t], &[&[0], &[0]], &[&[0], &[]]),
        ),
    ] {
        assert_eq!(extract(&g), Err(Error::ExtractionStalled), "{name}");
    }
    // A closed spider is the scalar 1 + exp(i pi/4), beside one wire.
    let closed = diagram(&[P::ZERO, t], &[&[0]], &[&[0]]);
    let program = extract_program(&closed, limits, 1_000_000, exact()).unwrap();
    let factor = Cyclotomic8::ONE.checked_add(Cyclotomic8::omega(1)).unwrap();
    let wire = extract(&diagram(&[P::ZERO], &[&[0]], &[&[0]])).unwrap();
    let expected = wire.scalar_value().unwrap().checked_mul(factor);
    assert_eq!(program.scalar_value(), expected);
    // Two inputs and one output on a spider, and an output of another spider.
    let mut g = Graph::default();
    let site = g.space().standard_site().unwrap();
    let spiders = [0, 1].map(|_| g.add_node(NodeKind::ZSpider, site, zero).unwrap());
    let ends = [0, 0, 0, 1].map(|k| {
        let end = g.add_node(NodeKind::Boundary, site, None).unwrap();
        g.add_edge(end, spiders[k], EdgeKind::Plain).unwrap();
        end
    });
    g.set_boundaries(ends[..2].to_vec(), ends[2..].to_vec())
        .unwrap();
    assert_eq!(extract(&g), Err(Error::ExtractionStalled));
    // The same construction with an invertible matrix is a circuit.
    let good = diagram(&[t, t], &[&[0], &[1]], &[&[0, 1], &[1]]);
    let checked = extract_program(&good, limits, 1_000_000, exact()).unwrap();
    assert_eq!(checked.t_count(), Some(2));
    let small = ProgramLimits {
        max_gates: 3,
        ..limits
    };
    let result = extract_program(&good, small, 1_000_000, none);
    assert_eq!(result, Err(Error::ProgramLimit(Some("max_gates"))));
    // Unverified resynthesis gives the same program as verified resynthesis.
    let unverified = SimplifyOptions {
        verification: none,
        ..options(Level::Full)
    };
    let plain = resynthesize(&checked, limits, unverified).unwrap();
    let verified = resynthesize(&checked, limits, options(Level::Full)).unwrap();
    assert_eq!(plain, verified);
    // Positions are not supported, and an empty space has no site.
    let mut space = EuclideanSpace::new(1);
    let empty = Graph::new(space.clone());
    let report = simplify(&empty, options(Level::Full)).unwrap();
    assert_eq!(report.graph.graph(), &empty);
    let sites = [0., 1.].map(|x| space.add_site(Point::new(vec![x]).unwrap()).unwrap());
    let mut placed = Graph::new(space);
    let ids = sites.map(|s| placed.add_node(NodeKind::ZSpider, s, zero).unwrap());
    placed
        .add_edge(ids[0], ids[1], EdgeKind::Transport)
        .unwrap();
    let result = simplify(&placed, options(Level::Full)).map(|_| ());
    assert_eq!(result, Err(Error::ExpectedOrdinaryZx));
}

/// Spiders, and those with phase +-pi/2 that have no boundary.
fn spiders(graph: &Graph) -> (usize, usize) {
    let boundary = |id| graph.node(id).unwrap().kind == NodeKind::Boundary;
    let inner = |id| {
        let ports = graph.ports(id).unwrap();
        let mut edges = ports.iter().map(|p| graph.edge(p.edge).unwrap());
        !edges.any(|e| e.endpoints.into_iter().any(boundary))
    };
    let all: Vec<_> = graph.nodes().filter(|(id, _)| !boundary(*id)).collect();
    let half = |x: P| x.denominator() == 2;
    let clifford = all
        .iter()
        .filter(|(id, n)| n.phase.is_some_and(half) && inner(*id));
    (all.len(), clifford.count())
}
#[test]
fn the_first_plain_boundary_stays_on_its_spider() {
    let cnot = Gate::Cnot {
        control: 0,
        target: 1,
    };
    let turn = |phase| Gate::ZPhase { qubit: 0, phase };
    // Spiders in graph-like form by hand: a wire needs one spider for each end and one between,
    // because two Hadamard edges give a plain wire; H needs only the two ends.
    let cases: [(usize, &[Gate], usize); 6] = [
        (1, &[], 3),
        (1, &[Gate::H(0)], 2),
        (1, &[turn(p(1, 2))], 3),
        (1, &[turn(p(1, 4))], 3),
        (2, &[Gate::H(1), cnot, Gate::H(1)], 6),
        (2, &[cnot], 6),
    ];
    for (qubits, gates, expected) in cases {
        let program = Program::new(qubits, gates.to_vec(), ProgramLimits::default()).unwrap();
        let graph = program.to_graph().unwrap();
        let once = simplify(&graph, SimplifyOptions::default()).unwrap();
        assert!(spiders(once.graph.graph()).0 <= expected, "{gates:?}");
        assert_eq!(spiders(once.graph.graph()).1, 0, "{gates:?}");
        // The default options compare the maps. A second pass adds nothing.
        let twice = simplify(once.graph.graph(), SimplifyOptions::default()).unwrap();
        assert!(spiders(twice.graph.graph()).0 <= expected, "{gates:?}");
    }
}
