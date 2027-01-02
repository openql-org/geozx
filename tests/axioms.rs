// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{
    rewrite::{SemanticVerification, Verification, axiom::*},
    *,
};

const ZERO: RationalPhase = RationalPhase::ZERO;
const WORK: usize = 1_000_000;
fn quarter(n: i128) -> RationalPhase {
    RationalPhase::new(n, 4).unwrap()
}
fn limits() -> EvaluationLimits {
    EvaluationLimits::default()
}
/// Every axiom, with all phases that are multiples of pi/4 and small arities.
fn instances() -> Vec<Axiom> {
    let mut all = vec![
        Axiom::S2,
        Axiom::S3,
        Axiom::E,
        Axiom::B1,
        Axiom::B2,
        Axiom::Eu,
        Axiom::Bw,
    ];
    for a in 0..8 {
        let alpha = quarter(a);
        all.extend([Axiom::K { alpha }, Axiom::Sup { alpha }]);
        all.extend((0..4).map(|legs| Axiom::H { alpha, legs }));
        for b in 0..8 {
            let beta = quarter(b);
            for legs in [[0, 0], [1, 0], [0, 2], [2, 1]] {
                for wires in 1..4 {
                    all.push(Axiom::S1 {
                        alpha,
                        beta,
                        legs,
                        wires,
                    });
                }
            }
            all.extend((0..8).map(|c| Axiom::C {
                alpha,
                beta,
                gamma: quarter(c),
            }));
        }
    }
    all
}
/// One instance of each axiom with phases that have no accidental symmetry.
fn representatives() -> Vec<Axiom> {
    let (alpha, beta, gamma) = (quarter(1), quarter(3), quarter(7));
    vec![
        Axiom::S1 {
            alpha,
            beta,
            legs: [2, 1],
            wires: 2,
        },
        Axiom::S2,
        Axiom::S3,
        Axiom::E,
        Axiom::B1,
        Axiom::B2,
        Axiom::K { alpha },
        Axiom::Sup { alpha: beta },
        Axiom::Eu,
        Axiom::H { alpha, legs: 3 },
        Axiom::C { alpha, beta, gamma },
        Axiom::Bw,
    ]
}
#[test]
fn all_axioms_are_exact_equations_in_both_colors() {
    for axiom in instances() {
        let step = AxiomStep::from(axiom);
        for step in [step, step.swap_colors()] {
            let [left, right] = step.sides().unwrap();
            for side in [&left, &right] {
                side.validate().unwrap();
                assert_eq!(side.scalar(), Cyclotomic8::ONE);
            }
            let value = evaluate(&left, limits()).unwrap();
            assert_eq!(evaluate(&right, limits()), Ok(value.clone()), "{step:?}");
            // The defining sum confirms the evaluator on the smaller sides.
            for side in [&left, &right] {
                if side.edge_count() <= 6 {
                    assert_eq!(evaluate_reference(side, limits()), Ok(value.clone()));
                }
            }
        }
    }
    let names: Vec<_> = representatives().iter().map(|a| a.name()).collect();
    let expected = [
        "S1", "S2", "S3", "E", "B1", "B2", "K", "SUP", "EU", "H", "C", "BW",
    ];
    assert_eq!(names, expected);
}
#[test]
fn closed_forms_of_selected_sides_follow_from_the_definitions() {
    let c = |n: [i128; 4], e| Cyclotomic8::new(n, e);
    let sides = |axiom: Axiom| axiom.equation().unwrap();
    let entries = |g: &Graph| evaluate(g, limits()).unwrap().data().to_vec();
    let (zero, one) = (Cyclotomic8::ZERO, Cyclotomic8::ONE);
    // H, and the empty diagram.
    let r = Cyclotomic8::inv_sqrt_two();
    assert_eq!(
        entries(&sides(Axiom::Eu)[1]),
        [r, r, r, c([0, -1, 0, 1], 1)]
    );
    assert_eq!(entries(&sides(Axiom::E)[0]), [one]);
    // sqrt(2)|0> twice. In the bialgebra a three-legged X spider has entries 1/sqrt(2).
    assert_eq!(
        entries(&sides(Axiom::B1)[0]),
        [Cyclotomic8::integer(2), zero, zero, zero]
    );
    let mut parity = [zero; 16];
    for (a, b) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
        parity[3 * (a ^ b) * 4 + 2 * a + b] = r;
    }
    assert_eq!(entries(&sides(Axiom::B2)[0]), parity);
    // With w = exp(i pi/4), each half of the left side of BW is the matrix
    // A = [[w/sqrt(2), i/sqrt(2)], [i, w]], and A diag(1, -i) A^T = i [[1, 1], [1, 0]].
    let i = c([0, 0, 1, 0], 0);
    assert_eq!(entries(&sides(Axiom::Bw)[0]), [i, i, i, zero]);
}
#[test]
fn every_axiom_rewrites_its_own_sides_in_both_directions() {
    for axiom in representatives() {
        let step = AxiomStep::from(axiom);
        for step in [step, step.swap_colors()] {
            for step in [step, step.reversed()] {
                let [source, target] = step.sides().unwrap();
                let found = find_occurrences(&source, step, 1000, WORK).unwrap();
                assert!(!found.is_empty(), "{step:?}");
                let mut reached = false;
                for at in found {
                    let mut graph = source.clone();
                    let report = apply(&mut graph, step, &at, Verification::default());
                    let report = report.unwrap();
                    assert_eq!(report.semantics, SemanticVerification::Exact);
                    assert_eq!((report.step, report.occurrence), (step.into(), at));
                    let added = graph.nodes().filter(|(id, _)| source.node(*id).is_err());
                    assert_eq!(report.added_nodes.len(), added.count());
                    assert_eq!(graph.scalar(), Cyclotomic8::ONE);
                    reached |= same_diagram(&graph, &target, WORK).unwrap();
                }
                assert!(reached, "{step:?}");
            }
        }
    }
}
/// Join a side to a surrounding diagram: phases on the legs, extra loops, and bystanders.
fn in_context(side: &Graph) -> Graph {
    let mut graph = side.clone();
    let site = graph.space().standard_site().unwrap();
    let ends = [graph.inputs(), graph.outputs()].concat();
    let mut frame = Graph::default();
    let mut boundary = vec![];
    for (k, _) in ends.iter().enumerate() {
        let wire = [
            (NodeKind::Boundary, None),
            (NodeKind::XSpider, Some(quarter(k as i128 + 1))),
            (NodeKind::Boundary, None),
        ];
        let ids = wire.map(|(kind, phase)| frame.add_node(kind, site, phase).unwrap());
        frame.add_edge(ids[0], ids[1], EdgeKind::Hadamard).unwrap();
        frame.add_edge(ids[1], ids[2], EdgeKind::Plain).unwrap();
        boundary.push(ids);
    }
    // Two legs also meet through a bystander.
    if let [a, b, ..] = boundary[..] {
        frame.add_edge(a[1], b[1], EdgeKind::Plain).unwrap();
    }
    let ids = |k: usize| boundary.iter().map(|ids| ids[k]).collect::<Vec<_>>();
    frame.set_boundaries(ids(0), ids(2)).unwrap();
    graph.set_boundaries(vec![], ends).unwrap();
    graph.multiply_scalar(Cyclotomic8::integer(3)).unwrap();
    frame.compose(&graph).unwrap()
}
#[test]
fn axioms_apply_inside_larger_diagrams() {
    for axiom in representatives() {
        for step in [axiom.into(), AxiomStep::from(axiom).reversed()] {
            let [source, _] = step.sides().unwrap();
            if source.node_count() == 0 {
                continue;
            }
            let mut graph = expose_generators(&in_context(&source)).unwrap();
            let before = evaluate(&graph, limits()).unwrap();
            let at = &find_occurrences(&graph, step, 1, WORK).unwrap()[0];
            apply(&mut graph, step, at, Verification::default()).unwrap();
            assert_eq!(evaluate(&graph, limits()), Ok(before));
            assert_eq!(graph.scalar(), Cyclotomic8::integer(3));
            assert!(graph.edges().all(|(_, e)| e.kind != EdgeKind::Hadamard));
        }
    }
}
fn chain(kinds: &[(NodeKind, Option<RationalPhase>)], edge: EdgeKind) -> Graph {
    let mut graph = Graph::default();
    let site = graph.space().standard_site().unwrap();
    let input = graph.add_node(NodeKind::Boundary, site, None).unwrap();
    let mut last = input;
    for &(kind, phase) in kinds {
        let id = graph.add_node(kind, site, phase).unwrap();
        graph.add_edge(last, id, edge).unwrap();
        last = id;
    }
    let output = graph.add_node(NodeKind::Boundary, site, None).unwrap();
    graph.add_edge(last, output, EdgeKind::Plain).unwrap();
    graph.set_boundaries(vec![input], vec![output]).unwrap();
    graph
}
/// Apply the first occurrence.
fn advance(proof: &mut Derivation, step: AxiomStep) {
    let at = find_occurrences(proof.current(), step, 1, WORK).unwrap();
    proof.step(step, &at[0], Verification::default()).unwrap();
}
#[test]
fn two_hadamards_cancel_by_a_recorded_derivation() {
    // H H = H X(0) H = Z(0) = wire uses S2 in both colors and H.
    let start = chain(&[(NodeKind::Hadamard, None); 2], EdgeKind::Plain);
    let mut proof = Derivation::new(&start).unwrap();
    let red = AxiomStep::from(Axiom::S2).swap_colors().reversed();
    let wires = find_occurrences(proof.current(), red, 10, WORK).unwrap();
    assert_eq!(wires.len(), 3);
    let between = wires[1].clone();
    proof.step(red, &between, Verification::default()).unwrap();
    let color = Axiom::H {
        alpha: ZERO,
        legs: 2,
    };
    advance(&mut proof, color.into());
    advance(&mut proof, Axiom::S2.into());
    let end = chain(&[], EdgeKind::Plain);
    assert_eq!(proof.steps().len(), 3);
    assert_eq!(proof.start(), &start);
    assert_eq!(proof.current().node_count(), 2);
    let check = Verification::default();
    assert_eq!(proof.proves(&end, check, WORK), Ok(true));
    // It proves nothing else, and a failed step is not recorded.
    let other = chain(&[(NodeKind::ZSpider, Some(ZERO))], EdgeKind::Plain);
    assert_eq!(proof.proves(&other, check, WORK), Ok(false));
    let before = proof.clone();
    let stale = proof.step(red, &between, check);
    assert_eq!(stale, Err(Error::StaleRewriteMatch));
    assert_eq!(proof, before);
}
#[test]
fn negated_phases_of_e_follow_from_h_and_e() {
    let axiom = AxiomStep::from(Axiom::E);
    let [left, empty] = axiom.sides().unwrap();
    let negated = left.adjoint().unwrap();
    assert!(
        find_occurrences(&negated, axiom, 10, WORK)
            .unwrap()
            .is_empty()
    );
    let mut proof = Derivation::new(&negated).unwrap();
    let h = |n| Axiom::H {
        alpha: quarter(n),
        legs: 1,
    };
    advance(&mut proof, AxiomStep::from(h(-1)).reversed());
    advance(&mut proof, h(1).into());
    advance(&mut proof, axiom);
    let result = proof.proves(&empty, Verification::default(), WORK);
    assert_eq!(result, Ok(true));
}
#[test]
fn a_spider_splits_along_the_listed_legs() {
    let phases = [quarter(1), quarter(2)];
    let split = AxiomStep::from(Axiom::S1 {
        alpha: phases[0],
        beta: phases[1],
        legs: [1, 2],
        wires: 1,
    });
    let [apart, fused] = split.sides().unwrap();
    let split = split.reversed();
    let mut at = find_occurrences(&fused, split, 10, WORK).unwrap().remove(0);
    let mut graph = fused.clone();
    apply(&mut graph, split, &at, Verification::default()).unwrap();
    assert_eq!(same_diagram(&graph, &apart, WORK), Ok(true));
    // Another order of the legs moves a different output to the first spider.
    at.legs.swap(0, 2);
    let mut graph = fused.clone();
    apply(&mut graph, split, &at, Verification::default()).unwrap();
    assert_eq!(same_diagram(&graph, &apart, WORK), Ok(false));
    let port = graph.ports(graph.outputs()[2]).unwrap()[0];
    let near = graph.edge(port.edge).unwrap().endpoints[1 - port.end];
    assert_eq!(graph.node(near).unwrap().phase, Some(phases[0]));
}
#[test]
fn loops_hadamard_edges_and_transports_keep_their_wires() {
    // A spider with a Plain loop: the loop is two legs, and becomes a closed wire.
    let mut graph = Graph::default();
    let site = graph.space().standard_site().unwrap();
    let a = graph.add_node(NodeKind::ZSpider, site, Some(ZERO)).unwrap();
    graph.add_edge(a, a, EdgeKind::Plain).unwrap();
    let step = AxiomStep::from(Axiom::S2);
    let at = find_occurrences(&graph, step, 10, WORK).unwrap();
    assert_eq!(at.len(), 1);
    apply(&mut graph, step, &at[0], Verification::default()).unwrap();
    let kinds: Vec<_> = graph.nodes().map(|(_, n)| n.kind).collect();
    assert_eq!(kinds, [NodeKind::Identity]);
    assert_eq!(graph.scalar(), Cyclotomic8::ONE);
    let two = Cyclotomic8::integer(2);
    assert_eq!(evaluate(&graph, limits()).unwrap().data(), [two]);
    // The closed wire can be opened again.
    let at = find_occurrences(&graph, step.reversed(), 10, WORK).unwrap();
    apply(&mut graph, step.reversed(), &at[0], Verification::default()).unwrap();
    assert_eq!(evaluate(&graph, limits()).unwrap().data(), [two]);

    // Two H edges need a derived rule to cancel; one H edge and a wire do not.
    let spider = [(NodeKind::ZSpider, Some(ZERO))];
    for (graph, nodes) in [
        (chain(&spider, EdgeKind::Hadamard), 2),
        (
            chain(&spider, EdgeKind::Hadamard)
                .compose(&chain(&spider, EdgeKind::Plain))
                .unwrap(),
            5,
        ),
    ] {
        let mut graph = graph;
        let at = find_occurrences(&graph, step, 1, WORK).unwrap();
        apply(&mut graph, step, &at[0], Verification::default()).unwrap();
        assert_eq!(graph.node_count(), nodes);
    }
    let mut double = Graph::default();
    let ids = [NodeKind::Boundary, NodeKind::ZSpider, NodeKind::Boundary]
        .map(|k| (k, (k == NodeKind::ZSpider).then_some(ZERO)))
        .map(|(k, phase)| double.add_node(k, site, phase).unwrap());
    for pair in ids.windows(2) {
        double
            .add_edge(pair[0], pair[1], EdgeKind::Hadamard)
            .unwrap();
    }
    double.set_boundaries(vec![ids[0]], vec![ids[2]]).unwrap();
    let exposed = expose_generators(&double).unwrap();
    assert_eq!((exposed.node_count(), exposed.edge_count()), (5, 4));
    assert_eq!(evaluate(&exposed, limits()), evaluate(&double, limits()));
    let at = find_occurrences(&double, step, 1, WORK).unwrap();
    apply(&mut double, step, &at[0], Verification::default()).unwrap();
    assert_eq!((double.node_count(), double.edge_count()), (3, 2));

    // Transport edges are legs like any other; their cost terms stay the same.
    let mut space = EuclideanSpace::new(1);
    let sites = [0., 1.].map(|x| space.add_site(Point::new(vec![x]).unwrap()).unwrap());
    let mut remote = Graph::new(space);
    let i = remote.add_node(NodeKind::Boundary, sites[0], None).unwrap();
    let s = remote
        .add_node(NodeKind::ZSpider, sites[1], Some(ZERO))
        .unwrap();
    let o = remote.add_node(NodeKind::Boundary, sites[1], None).unwrap();
    remote.add_edge(i, s, EdgeKind::Transport).unwrap();
    remote.add_edge(s, o, EdgeKind::Plain).unwrap();
    remote.set_boundaries(vec![i], vec![o]).unwrap();
    let cost = wire_cost(&remote);
    let at = find_occurrences(&remote, step, 10, WORK).unwrap();
    assert_eq!(at[0].site, sites[1]);
    apply(&mut remote, step, &at[0], Verification::default()).unwrap();
    assert_eq!(wire_cost(&remote), cost);
    assert_eq!(remote.node_count(), 3);
    // The empty side of E is available at each site.
    let create = AxiomStep::from(Axiom::E).reversed();
    let at = find_occurrences(&remote, create, 10, WORK).unwrap();
    assert_eq!(at.iter().map(|a| a.site).collect::<Vec<_>>(), sites);
    let report = apply(&mut remote, create, &at[0], Verification::NotRequested).unwrap();
    assert_eq!(report.semantics, SemanticVerification::NotRequested);
    for id in report.added_nodes {
        assert_eq!(remote.node(id).unwrap().site, sites[0]);
    }
    // Nodes at different sites never form one occurrence.
    let far = remote
        .add_node(NodeKind::ZSpider, sites[0], Some(quarter(1)))
        .unwrap();
    let near = remote
        .add_node(NodeKind::XSpider, sites[1], Some(quarter(-1)))
        .unwrap();
    remote.add_edge(far, near, EdgeKind::Transport).unwrap();
    let e = AxiomStep::from(Axiom::E);
    assert_eq!(find_occurrences(&remote, e, 10, WORK).unwrap().len(), 1);
}
#[test]
fn wrong_occurrences_limits_and_parameters_are_rejected() {
    let (alpha, beta) = (quarter(1), quarter(2));
    let fuse = |legs, wires| {
        AxiomStep::from(Axiom::S1 {
            alpha,
            beta,
            legs,
            wires,
        })
    };
    let arity = Error::InvalidArity {
        expected: 1,
        actual: 0,
    };
    assert_eq!(fuse([1, 1], 0).sides(), Err(arity));
    let step = fuse([1, 1], 2);
    let [source, _] = step.sides().unwrap();
    let good = find_occurrences(&source, step, 10, WORK).unwrap().remove(0);
    let check = Verification::default();
    let stale = |graph: &Graph, step, change: &dyn Fn(&mut Occurrence)| {
        let mut at = good.clone();
        change(&mut at);
        let mut changed = graph.clone();
        let result = apply(&mut changed, step, &at, check);
        assert_eq!(result, Err(Error::StaleRewriteMatch));
        assert_eq!(&changed, graph);
    };
    let boundary = source.outputs()[0];
    stale(&source, step, &|at| at.nodes.swap(0, 1));
    stale(&source, step, &|at| at.nodes.truncate(1));
    stale(&source, step, &|at| at.nodes[0] = boundary);
    stale(&source, step, &|at| at.legs.swap(0, 1));
    stale(&source, step, &|at| at.legs[1] = at.legs[0]);
    stale(&source, step, &|at| at.legs[0].end = 2);
    stale(&source, step, &|at| {
        // An inner edge is not a leg, and its other end is then unexplained.
        let inner = source.edges().next().unwrap().0;
        at.legs[0] = Port {
            edge: inner,
            end: 0,
        };
    });
    // The number of connecting wires must agree.
    stale(&source, fuse([1, 1], 1), &|_| {});
    let equal = AxiomStep::from(Axiom::S1 {
        alpha,
        beta: alpha,
        legs: [1, 1],
        wires: 2,
    });
    let [twins, _] = equal.sides().unwrap();
    stale(&twins, equal, &|at| at.nodes[1] = at.nodes[0]);
    // IDs from a larger graph.
    let other = Graph::default();
    stale(&other, step, &|_| {});
    let mut unknown = good.clone();
    let mut space = EuclideanSpace::new(1);
    space.add_site(Point::new(vec![0.]).unwrap()).unwrap();
    unknown.site = space.add_site(Point::new(vec![1.]).unwrap()).unwrap();
    let result = apply(&mut source.clone(), step, &unknown, check);
    assert_eq!(result, Err(Error::UnknownSite));
    // Connecting H edges are not wires.
    let mut mixed = Graph::default();
    let site = mixed.space().standard_site().unwrap();
    let ids = [alpha, beta].map(|p| mixed.add_node(NodeKind::ZSpider, site, Some(p)).unwrap());
    mixed.add_edge(ids[0], ids[1], EdgeKind::Hadamard).unwrap();
    let closed = fuse([0, 0], 1);
    assert_eq!(find_occurrences(&mixed, closed, 10, WORK), Ok(vec![]));
    let at = Occurrence {
        site,
        nodes: ids.to_vec(),
        legs: vec![],
    };
    let result = apply(&mut mixed, closed, &at, check);
    assert_eq!(result, Err(Error::StaleRewriteMatch));
    // Bare wires are the two ends of one Plain edge.
    let insert = AxiomStep::from(Axiom::S2).reversed();
    let mut line = chain(&[(NodeKind::Hadamard, None)], EdgeKind::Plain);
    let wires = find_occurrences(&line, insert, 10, WORK).unwrap();
    let crossed = Occurrence {
        legs: vec![wires[0].legs[0], wires[1].legs[1]],
        ..wires[0].clone()
    };
    let result = apply(&mut line, insert, &crossed, check);
    assert_eq!(result, Err(Error::StaleRewriteMatch));

    let mut beyond = wires[0].clone();
    beyond.legs[1].end = 2;
    let result = apply(&mut line, insert, &beyond, check);
    assert_eq!(result, Err(Error::StaleRewriteMatch));

    // Limits are inclusive.
    assert_eq!(find_occurrences(&source, step, 0, WORK), Ok(vec![]));
    assert_eq!(find_occurrences(&line, insert, 1, 0).unwrap().len(), 1);
    // Four hosts for the first node, and four more below its one match.
    assert_eq!(find_occurrences(&source, step, 9, 8).unwrap().len(), 1);
    let short = find_occurrences(&source, step, 9, 7);
    assert_eq!(short, Err(Error::GraphLikeLimit(Some("max_work"))));
    assert_eq!(
        same_diagram(&source, &source, 1),
        Err(Error::GraphLikeLimit(Some("max_work")))
    );
    let tight = Verification::Exact(EvaluationLimits {
        max_edges: 0,
        ..limits()
    });
    let mut graph = source.clone();
    let result = apply(&mut graph, step, &good, tight);
    assert_eq!(result, Err(Error::EvaluationLimit(Some("max_edges"))));
    assert_eq!(graph, source);
}
#[test]
fn diagram_comparison_sees_structure_and_not_names() {
    let same = |a: &Graph, b: &Graph| same_diagram(a, b, WORK).unwrap();
    let h = (NodeKind::Hadamard, None);
    let t = (NodeKind::ZSpider, Some(quarter(1)));
    let base = chain(&[h, t], EdgeKind::Plain);
    // Reading the chain backwards exchanges the nodes.
    let mut flipped = chain(&[t, h], EdgeKind::Plain);
    assert!(!same(&base, &flipped));
    let ends = (flipped.outputs().to_vec(), flipped.inputs().to_vec());
    flipped.set_boundaries(ends.0, ends.1).unwrap();
    assert!(same(&base, &flipped));
    // Equal matrices are not equal diagrams, and edge kinds and scalars count.
    assert!(!same(&chain(&[h, h], EdgeKind::Plain), &base));
    let edges = chain(&[t, t], EdgeKind::Hadamard);
    assert!(!same(&edges, &chain(&[t, t], EdgeKind::Plain)));
    let mut scaled = base.clone();
    scaled.multiply_scalar(Cyclotomic8::integer(2)).unwrap();
    assert!(!same(&base, &scaled));
}
