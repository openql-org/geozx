// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
#[path = "common/random.rs"]
mod random;
use geozx::{
    Cyclotomic8 as C, RationalPhase as P,
    algebra::ring::{CyclotomicRing, PrimeField, Ring},
    circuit::Gate,
    generate::RandomProgram,
    geometry::EuclideanMetric,
    numeric::evaluate_complex,
    program::{Program, ProgramLimits},
    rewrite::Verification,
    simplify::extract_program,
    spectrum::{PlacedState, SpectrumOptions},
    zh::*,
    *,
};
use random::Random;
use std::collections::BTreeMap;

fn limits() -> EvaluationLimits {
    EvaluationLimits {
        max_edges: 1024,
        ..Default::default()
    }
}
/// The defining sum over the values of all wires, ordered by outputs, then inputs.
fn definition<R: Ring>(ring: &R, d: &ZhDiagram<R>) -> Vec<R::Element> {
    let mut wires = vec![];
    for (a, node) in d.nodes() {
        let loops = node.legs().iter().filter(|&&b| b == a).count() / 2;
        wires.extend(std::iter::repeat_n((a, a), loops));
        wires.extend(node.legs().iter().filter(|&&b| b > a).map(|&b| (a, b)));
    }
    let open: Vec<_> = d.outputs().iter().chain(d.inputs()).copied().collect();
    let mut result = vec![ring.integer(0).unwrap(); 1 << open.len()];
    for bits in 0..1usize << wires.len() {
        let mut values: BTreeMap<ZhNodeId, Vec<usize>> = BTreeMap::new();
        for (k, &(a, b)) in wires.iter().enumerate() {
            values.entry(a).or_default().push(bits >> k & 1);
            values.entry(b).or_default().push(bits >> k & 1);
        }
        let mut term = d.scalar().clone();
        for (id, node) in d.nodes() {
            let legs = values.get(&id).cloned().unwrap_or_default();
            let ones = legs.iter().sum::<usize>();
            let value = match &node.kind {
                ZhKind::Boundary => continue,
                // The two terms coincide without legs.
                ZhKind::Z => ring.integer(i128::from(ones == 0) + i128::from(ones == legs.len())),
                ZhKind::H(a) if ones == legs.len() => Ok(a.clone()),
                ZhKind::H(_) => ring.integer(1),
            };
            term = ring.mul(&term, &value.unwrap()).unwrap();
        }
        let index = open.iter().fold(0, |i, id| 2 * i + values[id][0]);
        result[index] = ring.add(&result[index], &term).unwrap();
    }
    result
}
fn contract<R: Ring + Clone>(d: &ZhDiagram<R>) -> Vec<R::Element> {
    let tensor = d.to_network(limits()).unwrap().contract(limits()).unwrap();
    tensor.data().to_vec()
}
fn sums<R: Ring + Clone>(d: &ZhDiagram<R>) -> Vec<R::Element> {
    d.evaluate(limits()).unwrap().data().to_vec()
}
fn point() -> (EuclideanSpace, SiteId) {
    let space = EuclideanSpace::new(0);
    let site = space.standard_site().unwrap();
    (space, site)
}
/// Three open wires, `spiders` Z spiders, `boxes` H-boxes, and random extra wires.
fn random<R: Ring + Clone>(
    ring: &R,
    parameters: &[R::Element],
    [spiders, boxes, wires]: [usize; 3],
    seed: u64,
) -> ZhDiagram<R> {
    let mut random = Random(seed);
    let (space, site) = point();
    let mut d = ZhDiagram::new(ring.clone(), space).unwrap();
    let ends = [0; 3].map(|_| d.add_node(ZhKind::Boundary, site).unwrap());
    let mut inner = vec![];
    for k in 0..spiders + boxes {
        let a = parameters[random.below(parameters.len())].clone();
        let kind = if k < spiders { ZhKind::Z } else { ZhKind::H(a) };
        inner.push(d.add_node(kind, site).unwrap());
    }
    if random.below(4) == 0 {
        d.connect(ends[0], ends[1]).unwrap();
    } else {
        for end in &ends[..2] {
            d.connect(*end, inner[random.below(inner.len())]).unwrap();
        }
    }
    d.connect(ends[2], inner[random.below(inner.len())])
        .unwrap();
    for _ in 0..wires {
        let (a, b) = (random.below(inner.len()), random.below(inner.len()));
        d.connect(inner[a], inner[b]).unwrap();
    }
    d.set_boundaries(vec![ends[1]], vec![ends[0], ends[2]])
        .unwrap();
    d
}
/// Attach a spider with a one-legged box and one to three two-legged boxes.
fn add_star<R: Ring>(ring: &R, d: &mut ZhDiagram<R>, root: &R::Element, seed: u64) {
    let mut random = Random(seed);
    let spiders = d.nodes().filter(|(_, n)| n.kind == ZhKind::Z);
    let (spiders, sites): (Vec<_>, Vec<_>) = spiders.map(|(id, n)| (id, n.site)).unzip();
    let y = d.add_node(ZhKind::Z, sites[0]).unwrap();
    let h = d.add_node(ZhKind::H(root.clone()), sites[0]).unwrap();
    d.connect(y, h).unwrap();
    for _ in 0..1 + random.below(3) {
        let minus = ZhKind::H(ring.integer(-1).unwrap());
        let h = d.add_node(minus, sites[0]).unwrap();
        d.connect(y, h).unwrap();
        d.connect(h, spiders[random.below(spiders.len())]).unwrap();
    }
}
/// `root` is a square root of -1, if the ring has one.
fn check_random<R: Ring + Clone>(
    ring: &R,
    parameters: &[R::Element],
    root: Option<R::Element>,
) -> [usize; 3]
where
    R::Element: std::fmt::Debug,
{
    let mut used = [0; 3];
    for seed in 0..150 {
        let shape = [
            1 + seed as usize % 6,
            seed as usize % 5,
            4 + seed as usize % 6,
        ];
        let mut source = random(ring, parameters, shape, seed);
        if let (Some(root), 0) = (&root, seed % 3) {
            source = random(ring, parameters, [shape[0], shape[1], 2], seed);
            add_star(ring, &mut source, root, seed);
        }
        let expected = definition(ring, &source);
        assert_eq!(contract(&source), expected, "seed {seed}");
        assert_eq!(sums(&source), expected, "variables, seed {seed}");
        let mut d = source.clone();
        d.normalize().unwrap();
        d.validate().unwrap();
        assert_eq!(contract(&d), expected, "normalize, seed {seed}");
        for (_, node) in d.nodes().filter(|(_, n)| n.kind != ZhKind::Boundary) {
            let is_z = |id: &ZhNodeId| d.node(*id).unwrap().kind == ZhKind::Z;
            assert!(
                !node
                    .legs()
                    .iter()
                    .any(|id| is_z(id) == (node.kind == ZhKind::Z))
                    || {
                        // A Z spider may also touch boundaries.
                        node.kind == ZhKind::Z && !node.legs().iter().any(is_z)
                    }
            );
        }
        let report = d.simplify(ZhOptions::default()).unwrap();
        assert!(report.complete);
        d.validate().unwrap();
        assert_eq!(contract(&d), expected, "simplify, seed {seed}");
        for (total, n) in used
            .iter_mut()
            .zip([report.sums, report.hyperpivots, report.complements])
        {
            *total += n;
        }
    }
    used
}
#[test]
fn random_diagrams_keep_their_defining_sums_over_several_rings() {
    let i = C::omega(2);
    let minus = C::integer(-1);
    let phases = [minus, minus, minus, minus, i, C::omega(6), C::omega(1)];
    let used = check_random(&CyclotomicRing, &phases, Some(i));
    assert!(used.iter().all(|&n| n >= 15), "{used:?}");
    // Parameters that are no roots of unity, including zero and one.
    let general = [-1, -1, -1, 0, 1, 3].map(C::integer);
    check_random(&CyclotomicRing, &general, Some(i));
    for p in [2, 3, 5, 17] {
        let field = PrimeField::new(p).unwrap();
        let minus = u64::from(p) - 1;
        let mut parameters = vec![minus; 4];
        parameters.extend(0..u64::from(p).min(5));
        // 2^2 = -1 modulo 5, and 4^2 = -1 modulo 17.
        let root = [(5, 2), (17, 4)].into_iter().find(|(q, _)| *q == p);
        check_random(&field, &parameters, root.map(|(_, x)| x));
    }
}
#[test]
fn spiders_and_boxes_fuse_with_the_stated_factors() {
    let ring = CyclotomicRing;
    let minus = C::integer(-1);
    let (space, site) = point();
    // inner(a, b) - joint - outer(3; c), with a wire also joining inner and outer.
    let mut d = ZhDiagram::new(ring, space.clone()).unwrap();
    let ends = [0; 3].map(|_| d.add_node(ZhKind::Boundary, site).unwrap());
    let inner = d.add_node(ZhKind::H(minus), site).unwrap();
    let joint = d.add_node(ZhKind::H(minus), site).unwrap();
    let outer = d.add_node(ZhKind::H(C::integer(3)), site).unwrap();
    for (a, b) in [
        (ends[0], inner),
        (ends[1], inner),
        (inner, joint),
        (joint, outer),
        (outer, ends[2]),
        (inner, outer),
        (inner, inner),
    ] {
        d.connect(a, b).unwrap();
    }
    d.set_boundaries(vec![], ends.to_vec()).unwrap();
    let before = definition(&ring, &d);
    let unchanged = d.clone();
    for (a, b, c) in [
        (outer, joint, inner),
        (inner, outer, joint),
        (inner, inner, outer),
    ] {
        assert_eq!(d.fuse_boxes(a, b, c), Err(Error::InvalidGraphRewrite));
    }
    assert_eq!(
        d.fuse_boxes(ends[0], joint, outer),
        Err(Error::InvalidGraphRewrite)
    );
    assert_eq!(
        d.fuse_boxes(inner, joint, ends[0]),
        Err(Error::InvalidGraphRewrite)
    );
    assert_eq!(definition(&ring, &d), definition(&ring, &unchanged));
    d.fuse_boxes(inner, joint, outer).unwrap();
    assert_eq!(*d.scalar(), C::integer(2));
    assert_eq!(definition(&ring, &d), before);

    // Two Hadamards in a row are twice a wire.
    let mut d = ZhDiagram::new(ring, space.clone()).unwrap();
    let ends = [0; 2].map(|_| d.add_node(ZhKind::Boundary, site).unwrap());
    let [h, k] = [0; 2].map(|_| d.add_node(ZhKind::H(minus), site).unwrap());
    for (a, b) in [(ends[0], h), (h, k), (k, ends[1])] {
        d.connect(a, b).unwrap();
    }
    d.set_boundaries(vec![ends[0]], vec![ends[1]]).unwrap();
    d.simplify(ZhOptions::default()).unwrap();
    assert_eq!(d.nodes().count(), 3);
    assert_eq!(contract(&d), [2, 0, 0, 2].map(C::integer));

    // Fused Z spiders lose all wires between them.
    let mut d = ZhDiagram::new(ring, space).unwrap();
    let ends = [0; 2].map(|_| d.add_node(ZhKind::Boundary, site).unwrap());
    let [a, b] = [0; 2].map(|_| d.add_node(ZhKind::Z, site).unwrap());
    for (a, b) in [(ends[0], a), (a, b), (a, b), (b, b), (b, ends[1])] {
        d.connect(a, b).unwrap();
    }
    d.set_boundaries(vec![], ends.to_vec()).unwrap();
    for (x, y) in [(a, a), (a, ends[0]), (ends[0], a)] {
        assert_eq!(d.fuse_spiders(x, y), Err(Error::InvalidGraphRewrite));
    }
    d.fuse_spiders(a, b).unwrap();
    assert_eq!(d.fuse_spiders(a, b), Err(Error::InvalidGraphRewrite));
    assert_eq!(contract(&d), [1, 0, 0, 1].map(C::integer));
}
/// Variables with boundary legs for the first `open`, and boxes on sets of variables.
fn polynomial(
    open: usize,
    variables: usize,
    boxes: &[(&[usize], C)],
) -> (ZhDiagram<CyclotomicRing>, Vec<ZhNodeId>) {
    let (space, site) = point();
    let mut d = ZhDiagram::new(CyclotomicRing, space).unwrap();
    let z: Vec<_> = (0..variables)
        .map(|_| d.add_node(ZhKind::Z, site).unwrap())
        .collect();
    let mut ends = vec![];
    for &z in &z[..open] {
        ends.push(d.add_node(ZhKind::Boundary, site).unwrap());
        d.connect(z, *ends.last().unwrap()).unwrap();
    }
    for (support, a) in boxes {
        let h = d.add_node(ZhKind::H(*a), site).unwrap();
        for &k in *support {
            d.connect(h, z[k]).unwrap();
        }
    }
    d.set_boundaries(vec![], ends).unwrap();
    (d, z)
}
#[test]
fn hyperpivots_substitute_parities_and_complements_use_square_roots_of_minus_one() {
    let minus = C::integer(-1);
    // Sum over y, z of (-1)^(y (z + x0 x1 + x2)) w^(z x0) = 2 w^((x0 x1 xor x2) x0).
    let (mut d, z) = polynomial(
        3,
        5,
        &[
            (&[3, 4], minus),
            (&[3, 0, 1], minus),
            (&[3, 2], minus),
            (&[4, 0], C::omega(1)),
        ],
    );
    assert_eq!(d.hyperpivot(z[4], z[3]), Err(Error::InvalidGraphRewrite));
    assert_eq!(d.hyperpivot(z[3], z[2]), Err(Error::InvalidGraphRewrite));
    d.hyperpivot(z[3], z[4]).unwrap();
    let expected = (0..8usize).map(|x| {
        let [a, b, c] = [x >> 2 & 1, x >> 1 & 1, x & 1];
        C::integer(2)
            .checked_mul(C::omega((((a & b) ^ c) & a) as u8))
            .unwrap()
    });
    assert_eq!(contract(&d), expected.collect::<Vec<_>>());
    // Sum over y of i^y (-1)^(y (x0 + x1 + x2)) = (1 + i) (-i)^(x0 xor x1 xor x2).
    let i = C::omega(2);
    let (mut d, z) = polynomial(
        3,
        4,
        &[
            (&[3], i),
            (&[3, 0], minus),
            (&[3, 1], minus),
            (&[3, 2], minus),
        ],
    );
    assert_eq!(d.local_complement(z[0]), Err(Error::InvalidGraphRewrite));
    assert_eq!(d.sum_isolated(z[3]), Err(Error::InvalidGraphRewrite));
    d.local_complement(z[3]).unwrap();
    let factor = C::ONE.checked_add(i).unwrap();
    let expected = (0..8u8).map(|x| {
        let odd = x.count_ones() % 2 == 1;
        factor
            .checked_mul(if odd { C::omega(6) } else { C::ONE })
            .unwrap()
    });
    assert_eq!(contract(&d), expected.collect::<Vec<_>>());
    // A parameter of infinite order allows substitution of one monomial only.
    let three = C::integer(3);
    let one = [(&[2, 3][..], minus), (&[2, 0], minus), (&[3, 1], three)];
    let (mut d, z) = polynomial(2, 4, &one);
    d.hyperpivot(z[2], z[3]).unwrap();
    assert_eq!(contract(&d), [2, 2, 2, 6].map(C::integer));
    let two = [
        (&[2, 3][..], minus),
        (&[2, 0], minus),
        (&[2, 1], minus),
        (&[3], three),
    ];
    let (mut d, z) = polynomial(2, 4, &two);
    assert_eq!(d.hyperpivot(z[2], z[3]), Err(Error::InvalidGraphRewrite));
    let report = d.simplify(ZhOptions::default()).unwrap();
    assert_eq!((report.complete, report.hyperpivots), (true, 0));
    // Sum over y of (-1)^(y (z + x0 + x1)) 3^z = 2 3^(x0 xor x1).
    assert_eq!(contract(&d), [2, 6, 6, 2].map(C::integer));
    // Rules refuse spiders whose boxes are not in normal form.
    let (space, site) = point();
    let mut d = ZhDiagram::new(CyclotomicRing, space).unwrap();
    let [y, z] = [0; 2].map(|_| d.add_node(ZhKind::Z, site).unwrap());
    let [h, k] = [0; 2].map(|_| d.add_node(ZhKind::H(minus), site).unwrap());
    for (a, b) in [(y, h), (h, z), (z, k), (k, k)] {
        d.connect(a, b).unwrap();
    }
    assert_eq!(d.hyperpivot(y, z), Err(Error::InvalidGraphRewrite));
    let (mut e, spiders) = polynomial(0, 3, &[(&[0, 1], minus)]);
    e.connect(spiders[1], spiders[2]).unwrap();
    let refused = e.hyperpivot(spiders[0], spiders[1]);
    assert_eq!(refused, Err(Error::InvalidGraphRewrite));
    d.connect(y, h).unwrap();
    assert_eq!(d.sum_isolated(y), Err(Error::InvalidGraphRewrite));
    d.connect(z, y).unwrap();
    assert_eq!(d.sum_isolated(z), Err(Error::InvalidGraphRewrite));
}
#[test]
fn zx_diagrams_convert_in_both_directions() {
    for seed in 0..20 {
        let program = RandomProgram {
            qubits: 1 + seed as usize % 3,
            gates: 12,
            hadamard: 0.5,
            t: if seed % 3 == 0 { 0.5 } else { 0.3 },
            seed,
        };
        let program = program.generate(ProgramLimits::default()).unwrap();
        let graph = program.to_graph().unwrap();
        let expected = evaluate(&graph, limits()).unwrap();
        let mut d = ZhDiagram::from_graph(&graph).unwrap();
        assert_eq!(contract(&d), expected.data());
        // Reduction modulo 17 with exp(i pi/4) -> 2 commutes with evaluation.
        let field = PrimeField::new(17).unwrap();
        let modular = d.base_change(field, |x| field.reduce(*x, 2)).unwrap();
        let reduced = expected.data().iter().map(|x| field.reduce(*x, 2).unwrap());
        assert_eq!(sums(&modular), reduced.collect::<Vec<_>>());
        let before = d.nodes().count();
        d.simplify(ZhOptions::default()).unwrap();
        assert!(d.nodes().count() < before);
        let back = d.to_graph(10_000).unwrap();
        assert_eq!(evaluate(&back, limits()).unwrap(), expected);
    }
    // Every node and edge kind, self-loops, and sites.
    let mut space = EuclideanSpace::new(1);
    let sites = [0., 2.].map(|x| space.add_site(Point::new(vec![x]).unwrap()).unwrap());
    let mut g = Graph::new(space);
    let quarter = Some(P::new(1, 4).unwrap());
    let mut add = |kind, k: usize, phase| g.add_node(kind, sites[k], phase).unwrap();
    let ends = [
        add(NodeKind::Boundary, 0, None),
        add(NodeKind::Boundary, 1, None),
    ];
    let x = add(NodeKind::XSpider, 0, quarter);
    let z = add(NodeKind::ZSpider, 1, quarter);
    let h = add(NodeKind::Hadamard, 0, None);
    let i = add(NodeKind::Identity, 1, None);
    for (a, b, kind) in [
        (ends[0], x, EdgeKind::Hadamard),
        (x, x, EdgeKind::Plain),
        (x, h, EdgeKind::Plain),
        (h, z, EdgeKind::Transport),
        (x, z, EdgeKind::Transport),
        (z, i, EdgeKind::Plain),
        (i, ends[1], EdgeKind::Hadamard),
    ] {
        g.add_edge(a, b, kind).unwrap();
    }
    g.set_boundaries(vec![ends[0]], vec![ends[1]]).unwrap();
    g.multiply_scalar(C::integer(3)).unwrap();
    let d = ZhDiagram::from_graph(&g).unwrap();
    assert_eq!(contract(&d), evaluate(&g, limits()).unwrap().data());
    // Every transport keeps its length.
    let cost = d
        .to_network(limits())
        .unwrap()
        .wire_cost(&EuclideanMetric)
        .unwrap();
    assert_eq!(cost, wire_cost(&g).unwrap());
    let back = d.to_graph(1000).unwrap();
    assert_eq!(
        evaluate(&back, limits()).unwrap(),
        evaluate(&g, limits()).unwrap()
    );
    let eighth = Some(P::new(1, 8).unwrap());
    let mut g = Graph::default();
    let site = g.space().standard_site().unwrap();
    g.add_node(NodeKind::ZSpider, site, eighth).unwrap();
    assert_eq!(
        ZhDiagram::from_graph(&g).unwrap_err(),
        Error::UnsupportedPhase
    );
}
#[test]
fn boxes_become_phase_gadgets_and_extractable_circuits() {
    // Diagonal gates with every power of w on up to four wires.
    for n in 1..5usize {
        for power in 0..8u8 {
            let mut space = EuclideanSpace::new(1);
            let sites: Vec<_> = (0..n)
                .map(|k| space.add_site(Point::new(vec![k as f64]).unwrap()).unwrap())
                .collect();
            let mut d = ZhDiagram::new(CyclotomicRing, space).unwrap();
            let h = d.add_node(ZhKind::H(C::omega(power)), sites[0]).unwrap();
            let (mut inputs, mut outputs) = (vec![], vec![]);
            for &site in &sites {
                let z = d.add_node(ZhKind::Z, site).unwrap();
                for list in [&mut inputs, &mut outputs] {
                    list.push(d.add_node(ZhKind::Boundary, site).unwrap());
                    d.connect(z, *list.last().unwrap()).unwrap();
                }
                d.connect(z, h).unwrap();
            }
            d.set_boundaries(inputs, outputs).unwrap();
            let graph = d.to_graph(100).unwrap();
            let matrix = evaluate_complex(&graph, limits()).unwrap();
            let last = (1usize << n) - 1;
            for row in 0..=last {
                for column in 0..=last {
                    let angle = std::f64::consts::FRAC_PI_4 * f64::from(power);
                    let (re, im) = match row == column {
                        true if row == last => (angle.cos(), angle.sin()),
                        true => (1., 0.),
                        false => (0., 0.),
                    };
                    let actual = matrix.get(row, column).unwrap();
                    assert!((actual.re - re).hypot(actual.im - im) < 1e-9);
                }
            }
            if n == 3 && power == 4 {
                // CCZ: three boundaries at each end, three spiders, four gadgets.
                assert_eq!(graph.node_count(), 17);
                assert_eq!(
                    d.to_graph(16).unwrap_err(),
                    Error::ConstructionLimit(Some("max_nodes"))
                );
                assert_eq!(
                    d.to_graph(8).unwrap_err(),
                    Error::ConstructionLimit(Some("max_nodes"))
                );
                let flat = graph.forget_geometry().unwrap();
                let limit = ProgramLimits::default();
                let work = 1 << 20;
                let program =
                    extract_program(&flat, limit, work, Verification::Exact(limits())).unwrap();
                let circuit = program.to_graph().unwrap();
                let exact = evaluate(&graph, limits()).unwrap();
                assert_eq!(evaluate(&circuit, limits()).unwrap(), exact);
            }
        }
    }
    let (d, _) = polynomial(1, 1, &[]);
    assert_eq!(d.to_graph(2).unwrap().node_count(), 2);
    assert_eq!(
        d.to_graph(1).unwrap_err(),
        Error::ConstructionLimit(Some("max_nodes"))
    );
    let (d, _) = polynomial(1, 1, &[(&[0], C::integer(3))]);
    assert_eq!(d.to_graph(100).unwrap_err(), Error::UnsupportedCoefficient);
}
/// The norm of the AKLT ring of n sites: |01> - |10> on every link and the projector
/// (1 + SWAP) / 2 on the two spins of every site.
fn aklt(n: usize) -> ZhDiagram<CyclotomicRing> {
    let mut space = EuclideanSpace::new(2);
    let mut d_sites = vec![];
    for k in 0..n {
        let angle = 2. * std::f64::consts::PI * k as f64 / n as f64;
        d_sites.push(
            space
                .add_site(Point::new(vec![angle.cos(), angle.sin()]).unwrap())
                .unwrap(),
        );
    }
    let mut d = ZhDiagram::new(CyclotomicRing, space).unwrap();
    let minus = C::integer(-1);
    let mut spins = vec![];
    for &site in &d_sites {
        // Inputs a, b and outputs p, q. With s = a xor b and a control c:
        // q = b xor (c s) and p = s xor q.
        let [a, b, p, q, s, c] = [0; 6].map(|_| d.add_node(ZhKind::Z, site).unwrap());
        for terms in [
            vec![vec![a], vec![b], vec![s]],
            vec![vec![b], vec![c, s], vec![q]],
            vec![vec![s], vec![q], vec![p]],
        ] {
            // Sum over y of (-1)^(y t) is 2 if the parity t is even.
            let y = d.add_node(ZhKind::Z, site).unwrap();
            for term in terms {
                let h = d.add_node(ZhKind::H(minus), site).unwrap();
                d.connect(h, y).unwrap();
                for z in term {
                    d.connect(h, z).unwrap();
                }
            }
        }
        d.multiply_scalar(&C::new([1, 0, 0, 0], 4)).unwrap();
        spins.push([[a, p], [b, q]]);
    }
    for k in 0..n {
        // The bra and the ket each carry a singlet (-1)^u |u, 1 xor u>.
        for layer in 0..2 {
            let (u, v) = (spins[k][1][layer], spins[(k + 1) % n][0][layer]);
            let site = d_sites[k];
            let sign = d.add_node(ZhKind::H(minus), site).unwrap();
            d.connect(sign, u).unwrap();
            let y = d.add_node(ZhKind::Z, site).unwrap();
            let odd = d.add_node(ZhKind::H(minus), site).unwrap();
            d.connect(odd, y).unwrap();
            for end in [u, v] {
                let h = d.add_node(ZhKind::H(minus), site).unwrap();
                d.connect(h, y).unwrap();
                d.connect(h, end).unwrap();
            }
            d.multiply_scalar(&C::new([1, 0, 0, 0], 1)).unwrap();
        }
    }
    d
}
#[test]
fn aklt_rings_have_their_known_norm_and_vanish_modulo_three() {
    let field = PrimeField::new(3).unwrap();
    for n in [2, 3, 4, 5, 12] {
        // Expand 1 - s.s = 2 |singlet><singlet| and 3 + s.s = 4 P in Pauli matrices: only
        // equal choices around the ring have a trace, so the norm is
        // 4^n ((3/8)^n + 3 (-1/8)^n).
        let sign = if n % 2 == 0 { 1 } else { -1 };
        let norm = C::new([3i128.pow(n) + 3 * sign, 0, 0, 0], n);
        let mut d = aklt(n as usize);
        let before = d.nodes().count();
        assert_eq!(sums(&d), [norm]);
        let report = d.simplify(ZhOptions::default()).unwrap();
        assert!(report.hyperpivots > 0 && d.nodes().count() < before);
        assert_eq!(sums(&d), [norm]);
        let half = field.invert(2).unwrap();
        let modular = d.base_change(field, |x| {
            let power = field.power(&half, u64::from(x.exponent()))?;
            field.mul(&field.integer(x.coefficients()[0])?, &power)
        });
        assert_eq!(sums(&modular.unwrap()), [0]);
    }
}
#[test]
fn shared_labels_bound_cut_ranks_from_below() {
    let mut space = EuclideanSpace::new(2);
    let points = [[0., 0.], [3., 0.], [0., 4.], [1., 1.]];
    let sites = points.map(|x| space.add_site(Point::new(x.to_vec()).unwrap()).unwrap());
    let minus = C::integer(-1);
    let mut random = Random(5);
    for _ in 0..12 {
        // Two copied bits u at sites 0, 1, 2 and v at 1, 3, with random phases.
        let mut d = ZhDiagram::new(CyclotomicRing, space.clone()).unwrap();
        let [u, v] = [0; 2].map(|_| d.add_node(ZhKind::Z, sites[3]).unwrap());
        let mut ends = vec![];
        // Outputs alternate between the labels.
        for (z, site) in [(u, 0), (v, 1), (u, 1), (v, 3), (u, 2)] {
            let end = d.add_node(ZhKind::Boundary, sites[site]).unwrap();
            d.connect(z, end).unwrap();
            ends.push(end);
        }
        for support in [vec![u], vec![v], vec![u, v]] {
            let a = [minus, C::omega(1), C::integer(3), C::ONE][random.below(4)];
            let h = d.add_node(ZhKind::H(a), sites[0]).unwrap();
            for z in support {
                d.connect(h, z).unwrap();
            }
        }
        d.set_boundaries(vec![], ends).unwrap();
        d.multiply_scalar(&C::new([1, 1, 0, 0], 3)).unwrap();
        let labels = d.shared_labels().unwrap();
        assert_eq!(labels.axes, [0, 2, 4, 1, 3]);
        // A right triangle with sides 3, 4, 5, and a wire of length sqrt(5).
        let weight = labels.product.weighted_length().unwrap();
        assert!((weight - 6. - 5f64.sqrt()).abs() < 1e-12);
        let network = d.to_network(limits()).unwrap();
        let tensor = network.contract(limits()).unwrap();
        for cut in 0..32usize {
            let side: Vec<_> = (0..5).map(|k| cut >> k & 1 == 1).collect();
            let sorted: Vec<_> = labels.axes.iter().map(|&k| side[k]).collect();
            let rank = tensor
                .flattening_rank(&CyclotomicRing, &side, 1 << 20)
                .unwrap();
            assert!(rank >= labels.product.cut_rank(&sorted).unwrap());
        }
        let state = PlacedState::from_network(&network, limits()).unwrap();
        let value = state.estimate(SpectrumOptions::default()).unwrap().value;
        assert!(value > weight - 1e-3, "{value} {weight}");
    }
    let refused = |d: &ZhDiagram<CyclotomicRing>| d.shared_labels().unwrap_err();
    for a in [
        C::integer(2),
        C::new([1, 0, 0, 0], 1),
        C::new([1, 1, 0, 0], 0),
    ] {
        assert_eq!(
            refused(&polynomial(1, 1, &[(&[0], a)]).0),
            Error::UnsupportedCoefficient
        );
    }
    assert_eq!(refused(&polynomial(0, 1, &[]).0), Error::InvalidBoundary);
    let (mut d, _) = polynomial(1, 1, &[]);
    d.multiply_scalar(&C::ZERO).unwrap();
    assert_eq!(refused(&d), Error::UnsupportedCoefficient);
}
#[test]
fn invalid_diagrams_and_exhausted_limits_are_reported() {
    let (space, site) = point();
    let mut d = ZhDiagram::new(CyclotomicRing, space).unwrap();
    let mut other = EuclideanSpace::new(1);
    let mut far = site;
    for x in 0..3 {
        far = other
            .add_site(Point::new(vec![f64::from(x)]).unwrap())
            .unwrap();
    }
    assert_eq!(d.add_node(ZhKind::Z, far), Err(Error::UnknownSite));
    assert_eq!(d.space().dimension(), 0);
    let z = d.add_node(ZhKind::Z, site).unwrap();
    let end = d.add_node(ZhKind::Boundary, site).unwrap();
    let (larger, ids) = polynomial(0, 5, &[]);
    assert!(larger.node(ids[4]).is_ok());
    for (a, b) in [(ids[4], z), (z, ids[4])] {
        assert_eq!(d.connect(a, b), Err(Error::UnknownNode));
    }
    assert_eq!(d.validate(), Err(Error::InvalidBoundary));
    for (inputs, outputs) in [
        (vec![], vec![]),
        (vec![z], vec![end]),
        (vec![end], vec![end]),
    ] {
        assert_eq!(
            d.set_boundaries(inputs, outputs),
            Err(Error::InvalidBoundary)
        );
    }
    d.set_boundaries(vec![end], vec![]).unwrap();
    let arity = Error::InvalidArity {
        expected: 1,
        actual: 0,
    };
    assert_eq!(d.validate(), Err(arity));
    d.connect(z, end).unwrap();
    d.validate().unwrap();
    let tight = EvaluationLimits {
        max_entries: 3,
        ..limits()
    };
    assert_eq!(
        d.to_network(tight).unwrap_err(),
        Error::EvaluationLimit(Some("max_entries"))
    );
    // A scalar alone needs a site.
    let mut empty = ZhDiagram::new(CyclotomicRing, EuclideanSpace::new(1)).unwrap();
    assert!(contract(&empty) == [C::ONE]);
    empty.multiply_scalar(&C::integer(2)).unwrap();
    assert_eq!(empty.to_network(limits()).unwrap_err(), Error::UnknownSite);
    // Every work limit leaves a valid diagram with the same value.
    let source = aklt(2);
    // (3^2 + 3) / 2^2.
    let expected = [C::integer(3)];
    let mut stops = [0; 2];
    for exponent in 0..14 {
        let tight = EvaluationLimits {
            max_work: 1 << exponent,
            ..limits()
        };
        match source.evaluate(tight) {
            Ok(value) => {
                assert_eq!(value.data(), expected);
                stops[1] += 1;
            }
            Err(error) => {
                assert_eq!(error, Error::EvaluationLimit(Some("max_work")));
                stops[0] += 1;
            }
        }
    }
    assert!(stops.iter().all(|&n| n > 0), "{stops:?}");
    assert_eq!(
        source.evaluate(tight).unwrap_err(),
        Error::EvaluationLimit(Some("max_entries"))
    );
    let mut complete = [0; 2];
    for max_work in (0..1500).step_by(23) {
        let mut d = source.clone();
        let options = ZhOptions {
            max_work,
            ..Default::default()
        };
        let report = d.simplify(options).unwrap();
        complete[usize::from(report.complete)] += 1;
        d.validate().unwrap();
        assert_eq!(sums(&d), expected);
    }
    assert!(complete.iter().all(|&n| n > 0), "{complete:?}");
    // A growth limit of zero keeps a spider whose removal would add boxes.
    let minus = C::integer(-1);
    let boxes: &[(&[usize], C)] = &[
        (&[4], C::omega(2)),
        (&[4, 0], minus),
        (&[4, 1], minus),
        (&[4, 2], minus),
        (&[4, 3], minus),
    ];
    for (max_growth, left) in [(0, 1), (16, 0)] {
        let (mut d, _) = polynomial(4, 5, boxes);
        let options = ZhOptions {
            max_growth,
            ..Default::default()
        };
        d.simplify(options).unwrap();
        let spiders = d.nodes().filter(|(_, n)| n.kind == ZhKind::Z).count();
        assert_eq!(spiders, 4 + left);
    }
}
#[test]
fn a_toffoli_squared_simplifies_to_wires() {
    // Hadamards around two CCZ boxes, each pair on the target.
    let minus = C::integer(-1);
    let (mut d, _) = polynomial(
        4,
        7,
        &[
            (&[2, 4], minus),
            (&[0, 1, 4], minus),
            (&[4, 5], minus),
            (&[5, 6], minus),
            (&[0, 1, 6], minus),
            (&[6, 3], minus),
        ],
    );
    let report = d.simplify(ZhOptions::default()).unwrap();
    assert!(report.complete);
    // Controls 0 and 1 stay free, and the target wire joins 2 and 3.
    assert!(!d.nodes().any(|(_, n)| matches!(n.kind, ZhKind::H(_))));
    let spiders = d.nodes().filter(|(_, n)| n.kind == ZhKind::Z).count();
    assert_eq!((spiders, *d.scalar()), (3, C::integer(4)));
    // Two normalized Hadamard gates are a wire without a factor.
    let gates = vec![Gate::H(0), Gate::H(0)];
    let identity = Program::new(1, gates, ProgramLimits::default()).unwrap();
    let mut d = ZhDiagram::from_graph(&identity.to_graph().unwrap()).unwrap();
    d.simplify(ZhOptions::default()).unwrap();
    assert_eq!((d.nodes().count(), *d.scalar()), (3, C::ONE));
}
#[test]
fn an_overflow_leaves_the_diagram_unchanged() {
    // Every operation meets a product that does not fit into the coefficients, such as
    // 3^140, after it has already removed other boxes.
    let minus = C::integer(-1);
    let i = C::new([0, 0, 1, 0], 0);
    let big = C::integer(3i128.pow(70));
    type Change = fn(&mut ZhDiagram<CyclotomicRing>, &[ZhNodeId]) -> Result<()>;
    let simplify: Change = |d, _| d.simplify(ZhOptions::default()).map(|_| ());
    // Summing over 0 replaces 1 by 2, so the boxes on (1, 3) and (2, 3) merge.
    let pivot = [
        (&[0, 1][..], minus),
        (&[0, 2], minus),
        (&[1, 3], big),
        (&[2, 3], big),
    ];
    // Summing over 0 multiplies the box on 1 by -i, which negates its first coefficient.
    let huge = C::integer(i128::MIN);
    let complement = [(&[0][..], i), (&[0, 1], minus), (&[1], huge)];
    let equal = [(&[0, 1][..], minus), (&[2, 3], big), (&[2, 3], big)];
    type Boxes<'a> = &'a [(&'a [usize], C)];
    let cases: [(Boxes, Change); 5] = [
        (&pivot, |d, z| d.hyperpivot(z[0], z[1])),
        (&pivot, simplify),
        (&complement, |d, z| d.local_complement(z[0])),
        (&complement, simplify),
        (&equal, |d, _| d.normalize()),
    ];
    for (k, (boxes, change)) in cases.into_iter().enumerate() {
        let mut d = ZhDiagram::new(CyclotomicRing, EuclideanSpace::new(0)).unwrap();
        let site = d.space().standard_site().unwrap();
        let spiders = [0; 4].map(|_| d.add_node(ZhKind::Z, site).unwrap());
        for (support, parameter) in boxes {
            let id = d.add_node(ZhKind::H(*parameter), site).unwrap();
            for &z in *support {
                d.connect(id, spiders[z]).unwrap();
            }
        }
        let before = format!("{d:?}");
        let result = change(&mut d, &spiders);
        assert_eq!(result, Err(Error::ArithmeticOverflow), "case {k}");
        assert_eq!(format!("{d:?}"), before, "case {k}");
    }
}
