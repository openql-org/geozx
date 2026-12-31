// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
//! Independence of the axioms in the two minimal rulesets. Each test gives a property or an
//! interpretation of diagrams that is compatible with composition. If it is equal on both
//! sides of every axiom but one, that axiom does not follow from the others.
#[path = "common/axioms.rs"]
mod axioms;
use axioms::{Phase, limits, network, phase, sides, x, z};
use geozx::{numeric::evaluate_complex, rewrite::axiom::*, *};
use std::collections::BTreeMap;
use std::f64::consts::PI;

const ZERO: Phase = Phase::ZERO;

const SETS: [Ruleset; 2] = [Ruleset::Minimal, Ruleset::MinimalHadamard];
/// Axioms of a minimal set, with multiples of pi/4 and small arities.
fn rules(set: Ruleset) -> Vec<Axiom> {
    let quarter = |n| phase(n, 4);
    let mut rules = vec![Axiom::S2, Axiom::B1, Axiom::B2, Axiom::E, Axiom::Eu];
    for a in 0..8 {
        let alpha = quarter(a);
        rules.push(Axiom::Iv { alpha });
        rules.extend((0..3).map(|legs| Axiom::H { alpha, legs }));
        rules.push(Axiom::S1 {
            alpha,
            beta: quarter(3),
            legs: [1, 1],
            wires: 1 + a as usize % 3,
        });
        for b in 0..8 {
            let found = [
                Axiom::euler_zxz([alpha, quarter(2 * b), quarter(3 * b)]),
                Axiom::euler_zhz([alpha, quarter(b)]),
            ];
            // The exact ring of the models needs multiples of pi/4 on both sides.
            rules.extend(found.into_iter().flatten().filter(|axiom| match axiom {
                Axiom::EulerZxz { beta, gamma, .. } | Axiom::EulerZhz { beta, gamma, .. } => {
                    beta.iter().chain([gamma]).all(|p| 4 % p.denominator() == 0)
                }
                _ => unreachable!(),
            }));
        }
    }
    rules.retain(|&rule| set.contains(rule.into()).unwrap());
    rules
}
fn name(rule: &Axiom) -> &'static str {
    rule.name()
}
/// Require that a property of diagrams is equal on both sides of every rule except the
/// named one, which has an instance with different values.
fn isolates<T: PartialEq>(rules: &[Axiom], target: &str, value: impl Fn(&Graph) -> T) {
    let mut broken = false;
    for rule in rules {
        let [left, right] = sides(*rule);
        let equal = value(&left) == value(&right);
        assert!(equal || name(rule) == target, "{target}: {rule:?}");
        broken |= !equal;
    }
    assert!(broken, "{target}");
}
#[test]
fn structural_invariants_isolate_four_rules_of_each_set() {
    let degree = |g: &Graph, id| g.ports(id).unwrap().len();
    let large = |g: &Graph, kinds: &[NodeKind]| {
        let nodes = g.nodes().filter(|(_, n)| kinds.contains(&n.kind));
        nodes.filter(|(id, _)| degree(g, *id) >= 4).count()
    };
    // Which boundaries lie in one connected component.
    let connected = |g: &Graph| {
        let mut part: BTreeMap<_, _> = g.nodes().map(|(id, _)| (id, id)).collect();
        for (_, edge) in g.edges() {
            let [a, b] = edge.endpoints.map(|id| part[&id]);
            part.values_mut().filter(|p| **p == b).for_each(|p| *p = a);
        }
        let ends: Vec<_> = ends(g).iter().map(|id| part[id]).collect();
        let pairs = ends.iter().flat_map(|a| ends.iter().map(move |b| a == b));
        pairs.collect::<Vec<_>>()
    };
    for set in SETS {
        let mut rules = rules(set);
        let alpha = phase(1, 4);
        rules.extend((3..6).map(|legs| Axiom::H { alpha, legs }));
        rules.push(Axiom::S1 {
            alpha,
            beta: alpha,
            legs: [2, 2],
            wires: 1,
        });
        // Only S1 changes the number of spiders with four or more legs, only H that of
        // such X spiders, only B1 separates boundaries, and only E or IV has an empty side.
        let spiders = [NodeKind::ZSpider, NodeKind::XSpider];
        isolates(&rules, "S1", |g| large(g, &spiders));
        isolates(&rules, "H", |g| large(g, &spiders[1..]));
        isolates(&rules, "B1", connected);
        let empty = if set == Ruleset::Minimal { "E" } else { "IV" };
        isolates(&rules, empty, |g| g.node_count() == 0);
    }
}
fn scaled(graph: &Graph, factor: i128) -> Graph {
    let mut result = graph.clone();
    for (id, node) in graph.nodes() {
        if let Some(p) = node.phase {
            let p = phase(factor * p.numerator(), p.denominator());
            result.set_phase(id, p).unwrap();
        }
    }
    result
}
#[test]
fn multiplying_all_phases_isolates_the_euler_exchanges() {
    // The factor 9 keeps the constants pi/4 and pi/2 of the rules, the factor 0 only zero.
    let matrix = |factor| move |g: &Graph| evaluate(&scaled(g, factor), limits()).unwrap();
    isolates(&rules(Ruleset::MinimalHadamard), "EU-ZHZ", matrix(0));
    for rule in rules(Ruleset::Minimal) {
        let [left, right] = sides(rule).map(|g| matrix(9)(&g));
        assert_eq!(left, right, "{rule:?}");
    }
    // EU-ZXZ for three phases pi/4 has irrational phases on the right. The formula holds,
    // and fails when all phases are multiplied by 9.
    let rotate = |p: f64, m: [[f64; 2]; 4]| {
        let turn = |[re, im]: [f64; 2]| {
            let (s, c) = p.sin_cos();
            [re * c - im * s, re * s + im * c]
        };
        [m[0], m[1], turn(m[2]), turn(m[3])]
    };
    let h = |m: [[f64; 2]; 4]| {
        let mix = |a: usize, b: usize, s: f64| {
            [0, 1].map(|k| (m[a][k] + s * m[b][k]) * std::f64::consts::FRAC_1_SQRT_2)
        };
        [mix(0, 2, 1.), mix(1, 3, 1.), mix(0, 2, -1.), mix(1, 3, -1.)]
    };
    let unit = [[1., 0.], [0., 0.], [0., 0.], [1., 0.]];
    let (s, c) = (PI / 8.).sin_cos();
    let (z, w) = ([c * (PI / 4.).cos(), s], c * (PI / 4.).sin());
    let first = z[1].atan2(z[0]);
    let middle = 2. * w.atan2(z[0].hypot(z[1]));
    let gamma = PI / 4. - first + (PI / 4. - middle) / 2.;
    let distance = |factor: f64| {
        let a = factor * PI / 4.;
        let left = rotate(a, h(rotate(a, h(rotate(a, unit)))));
        let [b, m, g] = [first, middle, gamma].map(|p| factor * p);
        let right = h(rotate(b, h(rotate(m, h(rotate(b, h(unit)))))));
        let (s, c) = g.sin_cos();
        let right = right.map(|[re, im]| [re * c - im * s, re * s + im * c]);
        let pairs = left.iter().zip(&right);
        let gaps = pairs.map(|(a, b)| (a[0] - b[0]).hypot(a[1] - b[1]));
        gaps.fold(0., f64::max)
    };
    assert!(distance(1.) < 1e-12);
    assert!(distance(9.) > 0.1);
}
#[test]
fn tested_rational_exchanges_do_not_prove_every_rational_equation() {
    // All rational Euler exchanges on a grid stay true when all phases are multiplied by 9.
    let mut count = 0;
    let p = |n| phase(n, 12);
    let times = |p: Phase| phase(9 * p.numerator(), p.denominator());
    for a in 0..24 {
        for b in 0..24 {
            for c in 0..24 {
                let found = Axiom::euler_zxz([p(a), p(b), p(c)]);
                if let Ok(Axiom::EulerZxz { alpha, beta, gamma }) = found {
                    let scaled = Axiom::EulerZxz {
                        alpha: alpha.map(times),
                        beta: beta.map(times),
                        gamma: times(gamma),
                    };
                    assert!(scaled.equation().is_ok(), "{found:?}");
                    count += 1;
                }
            }
        }
    }
    assert!(count > 1000);
    // The phases 0, 2 pi/3, and 4 pi/3 on X(0) equal Z(0) joined by three wires, since the
    // product of 1 + r over the cube roots of unity r is 2. After multiplication the left
    // side has three phases zero, and its nonzero entry is four times larger.
    let leaves = [0, 2, 4].map(|n| z(phase(n, 3)));
    let left = network(
        &[&[x(ZERO)], &leaves[..]].concat(),
        &[[0, 1], [0, 2], [0, 3]],
        [&[], &[0]],
    );
    let right = network(&[x(ZERO), z(ZERO)], &[[0, 1]; 3], [&[], &[0]]);
    let value = |g: &Graph| {
        let m = evaluate_complex(g, limits()).unwrap();
        [m.data()[0], m.data()[1]].map(|e| [e.re, e.im])
    };
    let near = |a: [[f64; 2]; 2], b: [[f64; 2]; 2]| {
        let pairs = a.iter().flatten().zip(b.iter().flatten());
        pairs.into_iter().all(|(a, b)| (a - b).abs() < 1e-12)
    };
    assert!(near(value(&left), [[0.5, 0.], [0.5, 0.]]));
    assert!(near(value(&right), [[0.5, 0.], [0.5, 0.]]));
    assert!(near(value(&scaled(&left, 9)), [[2., 0.], [2., 0.]]));
    assert!(near(value(&scaled(&right, 9)), [[0.5, 0.], [0.5, 0.]]));
}

/// Two copies of a diagram, the second with exchanged colors, where H exchanges the copies.
fn doubled(graph: &Graph) -> Graph {
    let mut result = Graph::default();
    let site = result.space().standard_site().unwrap();
    let mut copies = BTreeMap::new();
    for (id, node) in graph.nodes() {
        let kinds = match node.kind {
            NodeKind::ZSpider => [NodeKind::ZSpider, NodeKind::XSpider],
            NodeKind::XSpider => [NodeKind::XSpider, NodeKind::ZSpider],
            NodeKind::Hadamard => [NodeKind::Identity; 2],
            kind => [kind; 2],
        };
        let pair = kinds.map(|kind| result.add_node(kind, site, node.phase).unwrap());
        copies.insert(id, pair);
    }
    for (_, edge) in graph.edges() {
        let ends = edge.endpoints.map(|id| {
            let pair = copies[&id];
            if graph.node(id).unwrap().kind == NodeKind::Hadamard {
                // The next leg sees the copies in the other order.
                copies.insert(id, [pair[1], pair[0]]);
            }
            pair
        });
        for (a, b) in ends[0].into_iter().zip(ends[1]) {
            result.add_edge(a, b, EdgeKind::Plain).unwrap();
        }
    }
    let both = |ids: &[NodeId]| ids.iter().flat_map(|id| copies[id]).collect();
    let (inputs, outputs) = (both(graph.inputs()), both(graph.outputs()));
    result.set_boundaries(inputs, outputs).unwrap();
    result
}
#[test]
fn exchanging_two_copies_isolates_the_decomposition_of_h() {
    let value = |g: &Graph| evaluate(&doubled(g), limits()).unwrap();
    isolates(&rules(Ruleset::Minimal), "EU", value);
}
/// Boundary nodes in order.
fn ends(graph: &Graph) -> Vec<NodeId> {
    [graph.inputs(), graph.outputs()].concat()
}

/// Whether a relation contains the given boundary values. Z spiders and H relate only
/// zeros; X spiders too, except that a two-legged X(0) is a wire.
fn related(graph: &Graph, values: usize) -> bool {
    let edges: Vec<_> = graph.edges().map(|(_, e)| e.endpoints).collect();
    let ends = ends(graph);
    (0..1usize << edges.len()).any(|bits| {
        graph.nodes().all(|(id, node)| {
            let at = edges.iter().enumerate();
            let legs = at.flat_map(|(k, e)| e.iter().filter(|&&n| n == id).map(move |_| k));
            let legs: Vec<_> = legs.map(|k| bits >> k & 1).collect();
            match node.kind {
                NodeKind::Boundary => {
                    let place = ends.iter().position(|&n| n == id).unwrap();
                    legs == [values >> place & 1]
                }
                NodeKind::XSpider if node.phase == Some(ZERO) && legs.len() == 2 => {
                    legs[0] == legs[1]
                }
                _ => legs.iter().all(|&bit| bit == 0),
            }
        })
    })
}
#[test]
fn a_relational_model_isolates_the_green_identity() {
    for set in SETS {
        isolates(&rules(set), "S2", |g| {
            let values = 0..1usize << ends(g).len();
            values.map(|v| related(g, v)).collect::<Vec<_>>()
        });
    }
}

/// a + b e with e^2 = 0.
#[derive(Clone, Copy, PartialEq, Debug)]
struct Dual(Cyclotomic8, Cyclotomic8);
impl Dual {
    const ZERO: Self = Self(Cyclotomic8::ZERO, Cyclotomic8::ZERO);
    const ONE: Self = Self(Cyclotomic8::ONE, Cyclotomic8::ZERO);
    fn add(self, o: Self) -> Self {
        Self(
            self.0.checked_add(o.0).unwrap(),
            self.1.checked_add(o.1).unwrap(),
        )
    }
    fn mul(self, o: Self) -> Self {
        let times = |a: Cyclotomic8, b| a.checked_mul(b).unwrap();
        let cross = times(self.0, o.1).checked_add(times(self.1, o.0));
        Self(times(self.0, o.0), cross.unwrap())
    }
}
type Square = [[Dual; 8]; 8];
/// Three copies of H, conjugated by 1 + e N for the antisymmetric N that rotates the
/// strings 100 to 010 - 001, 010 to 001 - 100, and 001 to 100 - 010.
fn twisted_hadamard() -> Square {
    let mut n = [[0; 8]; 8];
    for (from, to, minus) in [(4, 2, 1), (2, 1, 4), (1, 4, 2)] {
        n[to][from] = 1;
        n[minus][from] = -1;
    }
    let h = |a: usize, b: usize| 1 - 2 * ((a & b).count_ones() as i128 % 2);
    // The common factor is 1/sqrt(8).
    let scale = Cyclotomic8::inv_sqrt_two();
    let scale = scale
        .checked_mul(Cyclotomic8::new([1, 0, 0, 0], 1))
        .unwrap();
    let part = |k: i128| Cyclotomic8::integer(k).checked_mul(scale).unwrap();
    std::array::from_fn(|a| {
        std::array::from_fn(|b| {
            let turn = |k: usize| h(a, k) * n[k][b] - n[a][k] * h(k, b);
            Dual(part(h(a, b)), part((0..8).map(turn).sum()))
        })
    })
}
/// Values of a diagram for each choice of strings on its boundaries. Each node has a string; Z legs
/// carry it, X legs carry it through H', and an H node has one leg of each type.
fn values(graph: &Graph, h: &Square, choices: &[Vec<usize>]) -> Vec<Dual> {
    let ids: Vec<_> = graph.nodes().map(|(id, _)| id).collect();
    let place = |id| ids.iter().position(|&n| n == id).unwrap();
    let mut used = vec![false; ids.len()];
    let mut edges = vec![];
    for (_, edge) in graph.edges() {
        // Whether the leg is seen through H'; two such legs cancel, since H' H' = 1.
        let through = edge.endpoints.map(|id| {
            let kind = graph.node(id).unwrap().kind;
            let first = !std::mem::replace(&mut used[place(id)], true);
            kind == NodeKind::XSpider || kind == NodeKind::Hadamard && first
        });
        edges.push((edge.endpoints.map(place), through[0] != through[1]));
    }
    let ends = ends(graph);
    let boundary = |k: usize| ends.iter().position(|&n| n == ids[k]);
    let weight = |k: usize, s: usize| {
        let own = graph.node(ids[k]).unwrap().phase.unwrap_or(ZERO);
        let turns = own.numerator() * 4 / own.denominator() * s.count_ones() as i128;
        let root = Cyclotomic8::from_phase(phase(turns, 4)).unwrap();
        Dual(root, Cyclotomic8::ZERO)
    };
    // Sum over one connected component at a time, and once if it has no boundary.
    let mut left: Vec<_> = (0..ids.len()).collect();
    let mut totals = vec![Dual::ONE; choices.len()];
    while let Some(first) = left.pop() {
        let mut order = vec![first];
        while let Some(at) = left.iter().position(|&k| {
            let joins =
                |(e, _): &([usize; 2], bool)| e.contains(&k) && e.iter().any(|j| order.contains(j));
            edges.iter().any(joins)
        }) {
            order.push(left.remove(at));
        }
        let component = |fixed: &[usize]| {
            let mut partial = vec![(Vec::<usize>::new(), Dual::ONE)];
            for (step, &k) in order.iter().enumerate() {
                // Edges whose later end is this node, with both ends as places in the order.
                let place = |j: usize| order.iter().position(|&o| o == j);
                let here = edges.iter().filter_map(|&([a, b], through)| {
                    let ends = (place(a)?, place(b)?);
                    (ends.0.max(ends.1) == step).then_some((ends, through))
                });
                let here: Vec<_> = here.collect();
                let mut next = vec![];
                let options = match boundary(k) {
                    Some(at) => fixed[at]..fixed[at] + 1,
                    None => 0..8,
                };
                for s in options {
                    let weight = weight(k, s);
                    for (chosen, sum) in &partial {
                        let string = |at: usize| chosen.get(at).copied().unwrap_or(s);
                        let mut wires = here.iter().filter(|(_, through)| !through);
                        if !wires.all(|((a, b), _)| string(*a) == string(*b)) {
                            continue;
                        }
                        let twists = here.iter().filter(|(_, through)| *through);
                        let twists = twists.map(|((a, b), _)| h[string(*a)][string(*b)]);
                        let sum = twists.fold(sum.mul(weight), Dual::mul);
                        next.push(([&chosen[..], &[s]].concat(), sum));
                    }
                }
                partial = next;
            }
            partial.iter().fold(Dual::ZERO, |sum, (_, v)| sum.add(*v))
        };
        if order.iter().any(|&k| boundary(k).is_some()) {
            for (total, fixed) in totals.iter_mut().zip(choices) {
                *total = total.mul(component(fixed));
            }
        } else {
            let closed = component(&[]);
            totals
                .iter_mut()
                .for_each(|total| *total = total.mul(closed));
        }
    }
    totals
}
#[test]
fn a_model_over_dual_numbers_isolates_the_bialgebra() {
    let h = twisted_hadamard();
    for a in 0..8 {
        for b in 0..8 {
            assert_eq!(h[a][b], h[b][a]);
            let square = (0..8).fold(Dual::ZERO, |s, k| s.add(h[a][k].mul(h[k][b])));
            let unit = if a == b { Dual::ONE } else { Dual::ZERO };
            assert_eq!(square, unit);
        }
    }
    let check = |rule: Axiom| {
        let [left, right] = sides(rule);
        let count = ends(&left).len() as u32;
        assert!(count <= 2);
        let choices = (0..8usize.pow(count)).map(|v| vec![v % 8, v / 8]);
        let choices: Vec<_> = choices.collect();
        let [left, right] = [left, right].map(|g| values(&g, &h, &choices));
        assert_eq!(left, right, "{rule:?}");
    };
    let mut rules = rules(Ruleset::Minimal);
    let more = self::rules(Ruleset::MinimalHadamard);
    rules.extend(more.into_iter().filter(|rule| {
        let shared = Ruleset::Minimal.contains((*rule).into());
        shared == Ok(false)
    }));
    rules.retain(|&rule| rule != Axiom::B2);
    std::thread::scope(|scope| {
        for part in 0..4 {
            let mine = rules.iter().skip(part).step_by(4);
            scope.spawn(move || mine.for_each(|&rule| check(rule)));
        }
    });
    // Inputs 010 and 010, outputs 000 and 001: only the left side is not zero.
    let [left, right] = sides(Axiom::B2).map(|g| values(&g, &h, &[vec![2, 2, 0, 1]])[0]);
    assert_eq!(right, Dual::ZERO);
    let inv = Cyclotomic8::inv_sqrt_two();
    let quarter = Cyclotomic8::new([-1, 0, 0, 0], 1).checked_mul(inv).unwrap();
    assert_eq!(left, Dual(Cyclotomic8::ZERO, quarter));
}
