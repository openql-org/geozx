// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
#[path = "common/random.rs"]
mod random;
use geozx::{Cyclotomic8 as C, EdgeKind::*, NodeKind::*, RationalPhase as P, pauli::Pauli, *};
use geozx::{circuit::Gate, program::*, stabilizer::*};
use pauli_web::*;
use random::Random;

const AXES: [Pauli; 4] = [Pauli::I, Pauli::X, Pauli::Y, Pauli::Z];
const WORK: usize = 1 << 24;

fn phase(n: i128, d: i128) -> P {
    P::new(n, d).unwrap()
}
fn empty() -> (Graph, SiteId) {
    let space = EuclideanSpace::new(0);
    let site = space.standard_site().unwrap();
    (Graph::new(space), site)
}
/// Two inputs, two outputs, spiders of both colors with parallel edges and loops, and
/// two-legged nodes. The denominator 4 also gives other phases than multiples of 1/2.
fn random(spiders: usize, wires: usize, denominator: i128, seed: u64) -> Graph {
    let mut random = Random(seed);
    let (mut g, site) = empty();
    let ends = [0; 4].map(|_| g.add_node(Boundary, site, None).unwrap());
    let mut inner = vec![];
    for _ in 0..spiders {
        let kind = [ZSpider, XSpider][random.below(2)];
        let value = phase(random.below(2 * denominator as usize) as i128, denominator);
        inner.push(g.add_node(kind, site, Some(value)).unwrap());
    }
    // The less used of two random spiders keeps the tensors small.
    let mut used = vec![0; spiders];
    let mut pick = |random: &mut Random| {
        let (a, b) = (random.below(spiders), random.below(spiders));
        let k = if used[a] <= used[b] { a } else { b };
        used[k] += 1;
        inner[k]
    };
    let mut pairs = vec![];
    for end in ends {
        pairs.push((end, pick(&mut random)));
    }
    for _ in 0..wires {
        pairs.push((pick(&mut random), pick(&mut random)));
    }
    for (a, b) in pairs {
        let edge = [Plain, EdgeKind::Hadamard][random.below(2)];
        let (a, b) = if random.below(2) == 0 { (a, b) } else { (b, a) };
        if random.below(4) == 0 {
            let kind = [Identity, NodeKind::Hadamard][random.below(2)];
            let middle = g.add_node(kind, site, None).unwrap();
            g.add_edge(a, middle, edge).unwrap();
            g.add_edge(middle, b, Plain).unwrap();
        } else {
            g.add_edge(a, b, edge).unwrap();
        }
    }
    g.set_boundaries(vec![ends[0], ends[2]], vec![ends[3], ends[1]])
        .unwrap();
    g
}
/// The diagram with nodes for the errors, which act away from the node of their port.
fn with_errors(graph: &Graph, errors: &[(Port, Pauli)]) -> Matrix {
    let (mut g, _) = empty();
    g.space_mut().clone_from(graph.space());
    let mut names = std::collections::BTreeMap::new();
    for (id, node) in graph.nodes() {
        names.insert(id, g.add_node(node.kind, node.site, node.phase).unwrap());
    }
    g.multiply_scalar(graph.scalar()).unwrap();
    for (id, edge) in graph.edges() {
        let mut ends = edge.endpoints.map(|id| names[&id]);
        for (port, axis) in errors.iter().filter(|(port, _)| port.edge == id) {
            // Y = i X Z.
            let kinds: &[_] = match axis {
                Pauli::I => &[],
                Pauli::X => &[XSpider],
                Pauli::Y => &[ZSpider, XSpider],
                Pauli::Z => &[ZSpider],
            };
            if *axis == Pauli::Y {
                g.multiply_scalar(C::omega(2)).unwrap();
            }
            for &kind in kinds {
                let site = graph.node(edge.endpoints[port.end]).unwrap().site;
                let node = g.add_node(kind, site, Some(P::new(1, 1).unwrap())).unwrap();
                g.add_edge(ends[port.end], node, Plain).unwrap();
                ends[port.end] = node;
            }
        }
        g.add_edge(ends[0], ends[1], edge.kind).unwrap();
    }
    let side = |ids: &[NodeId]| ids.iter().map(|id| names[id]).collect();
    g.set_boundaries(side(graph.inputs()), side(graph.outputs()))
        .unwrap();
    matrix(&g)
}
fn matrix(graph: &Graph) -> Matrix {
    let limits = EvaluationLimits {
        max_edges: 1024,
        max_entries: 1 << 20,
        max_work: 1 << 34,
    };
    evaluate(graph, limits).unwrap()
}
/// i^phase P_out D P_in from the action of Pauli matrices on basis vectors.
fn surround(d: &Matrix, p: &BoundaryPauli) -> Vec<C> {
    // P|b> = i^k |b'> for a product on the bits of b, most significant first.
    let act = |axes: &[Pauli], b: usize| {
        let (mut power, mut image) = (0, b);
        for (k, axis) in axes.iter().rev().enumerate() {
            let one = b >> k & 1;
            if matches!(axis, Pauli::X | Pauli::Y) {
                image ^= 1 << k;
            }
            power += match axis {
                Pauli::I | Pauli::X => 0,
                Pauli::Y => 1 + 2 * one,
                Pauli::Z => 2 * one,
            };
        }
        (power, image)
    };
    let (rows, columns) = (1 << d.outputs(), 1 << d.inputs());
    let mut result = vec![C::ZERO; rows * columns];
    for row in 0..rows {
        let (left, image) = act(&p.outputs, row);
        for column in 0..columns {
            let (right, source) = act(&p.inputs, column);
            let unit = C::omega((2 * (usize::from(p.phase) + left + right) % 8) as u8);
            let value = d.get(row, source).unwrap().checked_mul(unit).unwrap();
            result[image * columns + column] = value;
        }
    }
    result
}
fn is_zero(d: &Matrix) -> bool {
    d.data().iter().all(|&value| value == C::ZERO)
}
/// Number of Pauli pairs that fix D up to a sign, by enumeration.
fn count(d: &Matrix) -> usize {
    let negative: Vec<_> = d
        .data()
        .iter()
        .map(|v| v.checked_mul(C::integer(-1)).unwrap())
        .collect();
    let fixes = |k: &usize| {
        let axes: Vec<_> = (0..4).map(|q| AXES[k >> (2 * q) & 3]).collect();
        let (outputs, inputs) = (axes[..2].to_vec(), axes[2..].to_vec());
        let image = surround(
            d,
            &BoundaryPauli {
                outputs,
                inputs,
                phase: 0,
            },
        );
        image == d.data() || image == negative
    };
    (0..256).filter(fixes).count()
}
#[test]
fn webs_are_all_stabilizers_with_exact_signs() {
    let (mut zero, mut regions, mut other) = (0, 0, 0);
    for seed in 0..600 {
        let denominator = [1, 2, 2, 4][seed as usize % 4];
        let g = random(1 + seed as usize % 7, seed as usize % 6, denominator, seed);
        let webs = PauliWebs::new(&g, WORK).unwrap();
        let d = matrix(&g);
        for web in webs.stabilizers() {
            assert!(!web.is_closed());
            assert_eq!(surround(&d, &web.boundary), d.data(), "seed {seed}");
        }
        let mut negative = false;
        for web in webs.detecting_regions() {
            assert!(web.is_closed() && web.boundary.phase % 2 == 0);
            negative |= web.boundary.phase == 2;
            regions += 1;
        }
        assert!(!negative || is_zero(&d), "seed {seed}");
        if denominator < 4 {
            // A Clifford diagram vanishes exactly if a closed web has a negative sign or a
            // spider without legs has the value 1 + exp(i pi).
            let isolated = g.nodes().any(|(id, node)| {
                let used = g.edges().any(|(_, edge)| edge.endpoints.contains(&id));
                !used && node.phase == Some(phase(1, 1))
            });
            assert_eq!(negative || isolated, is_zero(&d), "seed {seed}");
            assert_eq!(webs.stabilizers().len(), 4);
            zero += usize::from(negative);
        }
        if !is_zero(&d) {
            let all = count(&d);
            assert!(1 << webs.stabilizers().len() <= all);
            assert!(denominator == 4 || all == 16);
            other += usize::from(all < 16);
        }
    }
    assert!(
        zero > 10 && regions > 60 && other > 10,
        "{zero} {regions} {other}"
    );
}
/// Numbers of errors moved, errors not moved in spite of an empty syndrome, and errors that
/// make a nonzero diagram vanish.
fn check_errors(seeds: impl Iterator<Item = u64>) -> [usize; 3] {
    let mut found = [0; 3];
    for seed in seeds {
        let denominator = [1, 2, 2, 4][seed as usize % 4];
        let g = random(1 + seed as usize % 7, seed as usize % 6, denominator, seed);
        let webs = PauliWebs::new(&g, WORK).unwrap();
        let edges: Vec<_> = g.edges().map(|(id, _)| id).collect();
        let mut random = Random(!seed);
        let d = matrix(&g);
        for _ in 0..4 {
            let errors: Vec<_> = (0..random.below(5))
                .map(|_| {
                    let (edge, end) = (edges[random.below(edges.len())], random.below(2));
                    (Port { edge, end }, AXES[random.below(4)])
                })
                .collect();
            let actual = with_errors(&g, &errors);
            let syndrome = webs.syndrome(&errors).unwrap();
            let moved = webs.propagate(&errors).unwrap();
            if let Some(boundary) = &moved {
                assert_eq!(surround(&d, boundary), actual.data(), "seed {seed}");
                assert!(syndrome.is_empty());
                found[0] += 1;
            } else if denominator < 4 {
                assert!(!syndrome.is_empty());
            } else {
                found[1] += usize::from(syndrome.is_empty());
            }
            if !syndrome.is_empty() && !is_zero(&d) {
                assert!(is_zero(&actual), "seed {seed}");
                found[2] += 1;
            }
        }
    }
    found
}
#[test]
fn errors_move_to_the_boundary_or_are_detected() {
    let parts = std::thread::scope(|scope| {
        let parts = [0, 1, 2, 3].map(|part| {
            // Blocks of four seeds contain every denominator.
            scope.spawn(move || check_errors((0..600).filter(move |seed| seed / 4 % 4 == part)))
        });
        parts.map(|part| part.join().unwrap())
    });
    let found = [0, 1, 2].map(|k| parts.iter().map(|part| part[k]).sum::<usize>());
    assert!(found.iter().all(|&n| n > 20), "{found:?}");
}
/// CNOT maps X on the control to X on both wires, and Z on the target to Z on both.
#[test]
fn webs_of_programs_agree_with_the_tableau() {
    let gates = vec![
        Gate::H(0),
        Gate::Cnot {
            control: 0,
            target: 1,
        },
        Gate::ZPhase {
            qubit: 1,
            phase: phase(1, 2),
        },
        Gate::Cnot {
            control: 1,
            target: 2,
        },
        Gate::XPhase {
            qubit: 0,
            phase: phase(3, 2),
        },
    ];
    let limits = ProgramLimits::default();
    let program = Program::new(3, gates, limits).unwrap();
    let graph = program.to_graph().unwrap();
    let webs = PauliWebs::new(&graph, WORK).unwrap();
    assert_eq!(webs.stabilizers().len(), 6);
    assert!(webs.detecting_regions().is_empty());
    // P_out U P_in = +-U means that U maps P_in to +-P_out. A state prepared with P_in = +1
    // therefore has the expectation of that sign.
    for web in webs.stabilizers() {
        let mut state = StabilizerState::zero(3, StabilizerLimits::default()).unwrap();
        for (qubit, axis) in web.boundary.inputs.iter().enumerate() {
            // Prepare +1 of each axis from |0>.
            if matches!(axis, Pauli::X | Pauli::Y) {
                state.apply(Gate::H(qubit)).unwrap();
            }
            if *axis == Pauli::Y {
                state
                    .apply(Gate::ZPhase {
                        qubit,
                        phase: phase(1, 2),
                    })
                    .unwrap();
            }
        }
        for &gate in program.gates() {
            state.apply(gate).unwrap();
        }
        let sign = [PauliExpectation::Positive, PauliExpectation::Negative];
        assert_eq!(web.boundary.phase % 2, 0);
        let sign = sign[usize::from(web.boundary.phase / 2)];
        assert_eq!(state.expectation(&web.boundary.outputs), Ok(sign));
    }
    let cnot = vec![Gate::Cnot {
        control: 0,
        target: 1,
    }];
    let graph = Program::new(2, cnot, limits).unwrap().to_graph().unwrap();
    let webs = PauliWebs::new(&graph, WORK).unwrap();
    let ends = |id: NodeId| {
        graph.edges().find_map(|(edge, e)| {
            let end = e.endpoints.iter().position(|&other| other == id)?;
            Some(Port { edge, end })
        })
    };
    let input = |k: usize| ends(graph.inputs()[k]).unwrap();
    for (k, axis, outputs) in [
        (0, Pauli::X, [Pauli::X, Pauli::X]),
        (0, Pauli::Z, [Pauli::Z, Pauli::I]),
        (1, Pauli::X, [Pauli::I, Pauli::X]),
        (1, Pauli::Z, [Pauli::Z, Pauli::Z]),
    ] {
        // The error and the operator of one web act on the input; the web moves it.
        let moved = webs.propagate(&[(input(k), axis)]).unwrap().unwrap();
        let d = matrix(&graph);
        let expected = BoundaryPauli {
            outputs: outputs.to_vec(),
            inputs: vec![Pauli::I; 2],
            phase: 0,
        };
        assert_eq!(surround(&d, &moved), surround(&d, &expected));
    }
}
/// Two rounds of the parity check Z Z on two wires: one region compares both outcomes.
#[test]
fn a_repeated_check_detects_a_flip_between_the_rounds() {
    let (mut g, site) = empty();
    let mut node = |kind, value: Option<P>| g.add_node(kind, site, value).unwrap();
    let ends = [0; 4].map(|_| node(Boundary, None));
    let zero = Some(P::ZERO);
    let z = [0; 4].map(|_| node(ZSpider, zero));
    let checks = [0; 2].map(|_| node(XSpider, zero));
    let mut middle = vec![];
    for wire in 0..2 {
        g.add_edge(ends[wire], z[wire], Plain).unwrap();
        middle.push(g.add_edge(z[wire], z[2 + wire], Plain).unwrap());
        g.add_edge(z[2 + wire], ends[2 + wire], Plain).unwrap();
        g.add_edge(z[wire], checks[0], Plain).unwrap();
        g.add_edge(z[2 + wire], checks[1], Plain).unwrap();
    }
    g.set_boundaries(ends[..2].to_vec(), ends[2..].to_vec())
        .unwrap();
    let webs = PauliWebs::new(&g, WORK).unwrap();
    let [region] = webs.detecting_regions() else {
        panic!("one region expected");
    };
    assert_eq!(region.boundary.phase, 0);
    let port = |k: usize| Port {
        edge: middle[k],
        end: 0,
    };
    assert_eq!(webs.syndrome(&[(port(0), Pauli::X)]), Ok(vec![0]));
    assert_eq!(webs.syndrome(&[(port(1), Pauli::Y)]), Ok(vec![0]));
    assert_eq!(webs.syndrome(&[(port(0), Pauli::Z)]), Ok(vec![]));
    let both = [(port(0), Pauli::X), (port(1), Pauli::X)];
    assert_eq!(webs.syndrome(&both), Ok(vec![]));
    assert_eq!(webs.propagate(&both[..1]), Ok(None));
    assert!(webs.propagate(&both).unwrap().is_some());
}
#[test]
fn invalid_ports_and_limits_are_typed() {
    let g = random(3, 4, 2, 5);
    let webs = PauliWebs::new(&g, WORK).unwrap();
    let (edge, _) = g.edges().next().unwrap();
    let bad = (Port { edge, end: 2 }, Pauli::X);
    assert_eq!(webs.syndrome(&[bad]), Err(Error::UnknownEdge));
    assert_eq!(webs.propagate(&[bad]), Err(Error::UnknownEdge));
    let large = random(9, 9, 2, 5);
    let (edge, _) = large.edges().last().unwrap();
    let missing = (Port { edge, end: 0 }, Pauli::X);
    assert_eq!(webs.propagate(&[missing]), Err(Error::UnknownEdge));
    // The least sufficient budget is found by bisection; one less fails.
    let (mut low, mut high) = (0, WORK);
    while high - low > 1 {
        let middle = (low + high) / 2;
        match PauliWebs::new(&g, middle) {
            Ok(_) => high = middle,
            Err(error) => {
                assert_eq!(error, Error::PauliFlowLimit(Some("max_work")));
                low = middle;
            }
        }
    }
    assert!(high > 1 && PauliWebs::new(&g, high).is_ok());
    let (g, _) = empty();
    let webs = PauliWebs::new(&g, 0).unwrap();
    assert!(webs.stabilizers().is_empty() && webs.detecting_regions().is_empty());
}
