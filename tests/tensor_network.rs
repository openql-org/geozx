// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{
    Cyclotomic8 as C, RationalPhase as P,
    algebra::ring::{CyclotomicRing, PrimeField, Ring},
    circuit::Gate,
    generate::RandomProgram,
    geometry::EuclideanMetric,
    program::ProgramLimits,
    spectrum::{PlacedState, SpectrumOptions},
    tensor_network::*,
    *,
};

fn limits() -> EvaluationLimits {
    EvaluationLimits {
        max_edges: 1024,
        ..Default::default()
    }
}
fn integers(dimensions: &[usize], data: &[i128]) -> Tensor<C> {
    let data = data.iter().map(|&x| C::integer(x)).collect();
    Tensor::new(dimensions.to_vec(), data).unwrap()
}
fn leg(tensor: TensorId, axis: usize) -> Leg {
    Leg { tensor, axis }
}
/// Corners and centroid of a unit equilateral triangle.
fn triangle() -> (EuclideanSpace, Vec<SiteId>) {
    let mut space = EuclideanSpace::new(2);
    let h = 3f64.sqrt() / 2.;
    let sites = [[0., 0.], [1., 0.], [0.5, h], [0.5, h / 3.]]
        .map(|x| space.add_site(Point::new(x.to_vec()).unwrap()).unwrap());
    (space, sites.to_vec())
}
#[test]
fn a_placed_ghz_tensor_moves_to_the_centroid_without_changing() {
    let (space, sites) = triangle();
    let mut g = Graph::new(space);
    let zero = Some(P::ZERO);
    let hub = g.add_node(NodeKind::ZSpider, sites[0], zero).unwrap();
    let mut outputs = vec![];
    for (k, &site) in sites[..3].iter().enumerate() {
        let b = g.add_node(NodeKind::Boundary, site, None).unwrap();
        let kind = [EdgeKind::Plain, EdgeKind::Transport][k.min(1)];
        g.add_edge(hub, b, kind).unwrap();
        outputs.push(b);
    }
    g.set_boundaries(vec![], outputs).unwrap();
    let mut network = TensorNetwork::from_graph(&g, limits()).unwrap();
    // Two sides of length one; the center is at distance 1/sqrt(3) from each corner.
    let cost = network.wire_cost(&EuclideanMetric).unwrap();
    assert_eq!((cost, cost.value), (wire_cost(&g).unwrap(), 2.));
    let ghz = integers(&[2, 2, 2], &[1, 0, 0, 0, 0, 0, 0, 1]);
    assert_eq!(network.contract(limits()).unwrap(), ghz);
    let hub = network.tensors().next().unwrap().0;
    let improved = improve_placement(&mut network, &[hub], 10).unwrap();
    assert!((improved.value - 3f64.sqrt()).abs() < 1e-12);
    assert_eq!(improved.transport_count, 3);
    assert_eq!(network.tensors().next().unwrap().1.site, sites[3]);
    assert_eq!(network.contract(limits()).unwrap(), ghz);
}
#[test]
fn general_dimensions_contract_by_definition_and_weigh_transport() {
    // A (2x3) at the origin times B (3x4) at (3, 4): distance 5, bond log2(3).
    let mut space = EuclideanSpace::new(2);
    let mut site = |x: [f64; 2]| space.add_site(Point::new(x.to_vec()).unwrap()).unwrap();
    let (p, q) = (site([0., 0.]), site([3., 4.]));
    let mut network = TensorNetwork::new(CyclotomicRing, space);
    let a = integers(&[2, 3], &[1, 2, 3, 4, 5, 6]);
    let a = network.add_tensor(p, a).unwrap();
    let b = integers(&[3, 4], &[1, 0, 2, 0, 0, 1, 0, 2, 1, 1, 1, 1]);
    let b = network.add_tensor(q, b).unwrap();
    network.bond(leg(a, 1), leg(b, 0)).unwrap();
    // A trace, 1 + 5 + 9 = 15, and a disconnected vector.
    let t = network
        .add_tensor(p, integers(&[3, 3], &[1, 2, 3, 4, 5, 6, 7, 8, 9]))
        .unwrap();
    network.bond(leg(t, 0), leg(t, 1)).unwrap();
    let v = network.add_tensor(q, integers(&[2], &[1, -1])).unwrap();
    for open in [leg(b, 1), leg(v, 0), leg(a, 0)] {
        network.open(open).unwrap();
    }
    assert_eq!((network.bonds().len(), network.open_legs().len()), (2, 3));
    let cost = network.wire_cost(&EuclideanMetric).unwrap();
    assert!((cost.value - 5. * 3f64.log2()).abs() < 1e-12);
    assert_eq!(cost.transport_count, 1);
    let result = network.contract(limits()).unwrap();
    assert_eq!(result.dimensions(), [4, 2, 2]);
    let product = [[4, 5, 5, 7], [10, 11, 14, 16]];
    for (row, entries) in product.iter().enumerate() {
        for (column, value) in entries.iter().enumerate() {
            for (k, sign) in [15, -15].into_iter().enumerate() {
                let entry = result.data()[4 * column + 2 * k + row];
                assert_eq!(entry, C::integer(sign * value));
            }
        }
    }
    network.relocate(b, p).unwrap();
    assert_eq!(network.wire_cost(&EuclideanMetric).unwrap().value, 0.);
    assert_eq!(network.contract(limits()).unwrap(), result);
}
#[test]
fn placed_diagrams_agree_with_matrix_evaluation_and_with_reduction_at_a_prime() {
    // 2^4 = -1 modulo 17, so exp(i pi/4) -> 2 is a ring homomorphism.
    let field = PrimeField::new(17).unwrap();
    for seed in 0..12 {
        let program = RandomProgram {
            qubits: 1 + seed as usize % 3,
            gates: 14,
            hadamard: 0.5,
            t: 0.5,
            seed,
        };
        let mut program = program.generate(ProgramLimits::default()).unwrap();
        if program.qubits() > 1 {
            let mut gates = program.gates().to_vec();
            for k in 0..6 {
                let control = k % program.qubits();
                let target = (k + 1) % program.qubits();
                gates.insert(2 * k, Gate::Cnot { control, target });
            }
            let limits = ProgramLimits::default();
            program = program::Program::new(program.qubits(), gates, limits).unwrap();
        }
        let graph = program.to_graph().unwrap();
        let matrix = evaluate(&graph, limits()).unwrap();
        let network = TensorNetwork::from_graph(&graph, limits()).unwrap();
        let exact = network.contract(limits()).unwrap();
        assert_eq!(exact.data(), matrix.data());
        let reduce = |x: &C| field.reduce(*x, 2);
        let modular = network.base_change(field, reduce).unwrap();
        assert_eq!(
            modular.contract(limits()).unwrap(),
            exact.map(reduce).unwrap()
        );
    }
    // Every node and edge kind, with parallel edges and a direct wire.
    let mut g = Graph::default();
    let site = g.space().standard_site().unwrap();
    let mut add = |kind, phase: Option<P>| g.add_node(kind, site, phase).unwrap();
    let quarter = Some(P::new(1, 4).unwrap());
    let ends = [0; 4].map(|_| add(NodeKind::Boundary, None));
    let z = add(NodeKind::ZSpider, quarter);
    let x = add(NodeKind::XSpider, quarter);
    let h = add(NodeKind::Hadamard, None);
    let i = add(NodeKind::Identity, None);
    add(NodeKind::ZSpider, quarter);
    add(NodeKind::XSpider, quarter);
    for (a, b, kind) in [
        (ends[0], z, EdgeKind::Plain),
        (z, x, EdgeKind::Hadamard),
        (x, z, EdgeKind::Plain),
        (z, h, EdgeKind::Plain),
        (h, i, EdgeKind::Plain),
        (i, x, EdgeKind::Plain),
        (x, ends[1], EdgeKind::Plain),
        (ends[2], ends[3], EdgeKind::Hadamard),
    ] {
        g.add_edge(a, b, kind).unwrap();
    }
    g.set_boundaries(vec![ends[0], ends[3]], vec![ends[1], ends[2]])
        .unwrap();
    g.multiply_scalar(C::new([1, 2, 0, 0], 1)).unwrap();
    let network = TensorNetwork::from_graph(&g, limits()).unwrap();
    let result = network.contract(limits()).unwrap();
    assert_eq!(result.data(), evaluate(&g, limits()).unwrap().data());
}
#[test]
fn cut_ranks_can_drop_at_a_prime() {
    let rank = |tensor: &Tensor<C>, rows: &[bool]| {
        tensor
            .flattening_rank(&CyclotomicRing, rows, 10_000)
            .unwrap()
    };
    // Determinant 3: rank two in characteristic zero and rank one modulo three.
    let tensor = Tensor::new(vec![2, 2], vec![1u64, 1, 1, 4]).unwrap();
    let modulo = |p| {
        let field = PrimeField::new(p).unwrap();
        tensor.flattening_rank(&field, &[true, false], 100).unwrap()
    };
    assert_eq!(rank(&integers(&[2, 2], &[1, 1, 1, 4]), &[true, false]), 2);
    assert_eq!((modulo(3), modulo(5)), (1, 2));
    // Determinant w - 2 vanishes at one prime above 17, w -> 2, and not at w -> 8.
    let w = C::new([-1, 1, 0, 0], 0);
    let tensor = Tensor::new(vec![2, 2], vec![C::ONE, C::ONE, C::ONE, w]).unwrap();
    assert_eq!(rank(&tensor, &[false, true]), 2);
    let field = PrimeField::new(17).unwrap();
    for (root, expected) in [(2, 1), (8, 2)] {
        let reduced = tensor.map(|x| field.reduce(*x, root)).unwrap();
        let result = reduced.flattening_rank(&field, &[true, false], 100);
        assert_eq!(result, Ok(expected));
    }
    // A three-axis tensor e0 e0 e0 + e1 e1 e2 has every single-axis rank two, and the
    // trivial cut has rank one.
    let mut data = vec![0; 12];
    (data[0], data[11]) = (1, 1);
    let tensor = integers(&[2, 2, 3], &data);
    for rows in [
        [true, false, false],
        [false, true, false],
        [false, false, true],
    ] {
        assert_eq!(rank(&tensor, &rows), 2);
        assert_eq!(rank(&tensor, &rows.map(|r| !r)), 2);
    }
    assert_eq!(rank(&tensor, &[false; 3]), 1);
    assert_eq!(rank(&integers(&[2, 2], &[0; 4]), &[true, false]), 0);
}
#[test]
fn the_geometric_functional_covers_general_tensors_and_drops_at_a_prime() {
    let estimate = |state: PlacedState| state.estimate(SpectrumOptions::default()).unwrap().value;
    // On a line one cut separates two factors, so the value is distance log2(rank).
    let pair = |tensor: Tensor<C>| {
        let mut space = EuclideanSpace::new(1);
        let mut site = |x: f64| space.add_site(Point::new(vec![x]).unwrap()).unwrap();
        let (p, q) = (site(1.), site(6.));
        let mut network = TensorNetwork::new(CyclotomicRing, space);
        let n = tensor.dimensions()[1];
        let eye: Vec<_> = (0..n * n).map(|k| i128::from(k % (n + 1) == 0)).collect();
        let a = network.add_tensor(p, tensor).unwrap();
        let b = network.add_tensor(q, integers(&[n, n], &eye)).unwrap();
        network.bond(leg(a, 1), leg(b, 0)).unwrap();
        network.open(leg(a, 0)).unwrap();
        network.open(leg(b, 1)).unwrap();
        network
    };
    let qutrits = pair(integers(&[3, 3], &[1, 0, 0, 0, 1, 0, 0, 0, 1]));
    let state = PlacedState::from_network(&qutrits, limits()).unwrap();
    let ranks = RankLimits::default();
    let cut = state.state().log2_cut_rank(&[true, false], ranks);
    assert_eq!(cut, Err(Error::InvalidCut));
    let wrong = state.state().log2_cut_rank_estimate(&[true], ranks);
    assert_eq!(wrong, Err(Error::InvalidCut));
    assert!((estimate(state) - 5. * 3f64.log2()).abs() < 1e-12);
    // Determinant three: entangled in characteristic zero, a product modulo three.
    let network = pair(integers(&[2, 2], &[1, 1, 1, 4]));
    let state = PlacedState::from_network(&network, limits()).unwrap();
    assert_eq!(state.state().log2_cut_rank(&[true, false], ranks), Ok(1));
    assert_eq!(estimate(state), 5.);
    for (p, expected) in [(3, 0.), (5, 5.)] {
        let field = PrimeField::new(p).unwrap();
        let reduce = |x: &C| field.integer(x.coefficients()[0]);
        let reduced = network.base_change(field, reduce).unwrap();
        let state = PlacedState::from_network(&reduced, limits()).unwrap();
        assert_eq!(estimate(state), expected);
    }
    // W is no graph or CSS state. Its single-factor cuts all have rank two, so on the
    // unit triangle the value is half the perimeter, as for GHZ.
    let (space, sites) = triangle();
    let mut network = TensorNetwork::new(CyclotomicRing, space);
    let w = integers(&[2, 2, 2], &[0, 1, 1, 0, 1, 0, 0, 0]);
    let w = network.add_tensor(sites[3], w).unwrap();
    for (axis, &site) in sites[..3].iter().enumerate() {
        let eye = integers(&[2, 2], &[1, 0, 0, 1]);
        let end = network.add_tensor(site, eye).unwrap();
        network.bond(leg(w, axis), leg(end, 0)).unwrap();
        network.open(leg(end, 1)).unwrap();
    }
    let state = PlacedState::from_network(&network, limits()).unwrap();
    for side in [
        [true, false, false],
        [false, true, true],
        [false, false, true],
    ] {
        assert_eq!(state.state().log2_cut_rank(&side, ranks), Ok(1));
    }
    assert_eq!(state.state().log2_cut_rank(&[true; 3], ranks), Ok(0));
    assert!((estimate(state) - 1.5).abs() < 1e-4);
    // The zero tensor has no logarithmic rank.
    let zero = pair(integers(&[2, 2], &[0; 4]));
    let result = PlacedState::from_network(&zero, limits()).map(|_| ());
    assert_eq!(result, Err(Error::InvalidTensorNetwork));
}
#[test]
fn malformed_networks_and_budgets_are_rejected() {
    let shape = Err(Error::ShapeMismatch);
    let new = |d: &[usize], n: usize| Tensor::new(d.to_vec(), vec![C::ONE; n]).map(|_| ());
    assert_eq!(new(&[2, 3], 5), shape);
    assert_eq!(new(&[0], 0), shape);
    assert_eq!(new(&[usize::MAX, 2], 1), Err(Error::EvaluationLimit(None)));
    let (space, sites) = triangle();
    let mut other = space.clone();
    let foreign = other.add_site(Point::new(vec![9., 9.]).unwrap()).unwrap();
    let mut n = TensorNetwork::new(CyclotomicRing, space);
    let eye = integers(&[2, 2], &[1, 0, 0, 1]);
    assert_eq!(n.add_tensor(foreign, eye.clone()), Err(Error::UnknownSite));
    let a = n.add_tensor(sites[0], eye.clone()).unwrap();
    let b = n.add_tensor(sites[1], integers(&[2, 3], &[1; 6])).unwrap();
    let invalid = Err(Error::InvalidTensorNetwork);
    assert_eq!(n.bond(leg(a, 0), leg(b, 1)), shape);
    assert_eq!(n.bond(leg(a, 0), leg(a, 0)), invalid);
    assert_eq!(n.open(leg(a, 2)), invalid);
    n.bond(leg(a, 0), leg(b, 0)).unwrap();
    assert_eq!(n.bond(leg(a, 0), leg(a, 1)), invalid);
    assert_eq!(n.open(leg(b, 0)), invalid);
    assert_eq!(n.relocate(a, foreign), Err(Error::UnknownSite));
    n.open(leg(a, 1)).unwrap();
    // Leg b1 is neither bonded nor open.
    assert_eq!(n.contract(limits()).map(|_| ()), invalid);
    n.open(leg(b, 1)).unwrap();
    let result = n.contract(limits()).unwrap();
    assert_eq!(result, integers(&[2, 3], &[1; 6]));
    let run = |change: fn(&mut EvaluationLimits)| {
        let mut limits = limits();
        change(&mut limits);
        n.contract(limits).map(|_| ())
    };
    let limit = |name| Err(Error::EvaluationLimit(name));
    assert_eq!(run(|l| l.max_edges = 0), limit(Some("max_edges")));
    assert_eq!(run(|l| l.max_entries = 5), limit(Some("max_entries")));
    let enough = (0..).find(|&max_work| {
        let limits = EvaluationLimits {
            max_work,
            ..limits()
        };
        n.contract(limits).is_ok()
    });
    // Two copies of 4 + 6 entries, one pair, and 2 * 3 results with two terms each.
    assert_eq!(enough, Some(4 + 6 + 1 + 12 + 6));
    let invalid_cut = result.flattening_rank(&CyclotomicRing, &[true], 100);
    assert_eq!(invalid_cut, Err(Error::InvalidCut));
    let small = result.flattening_rank(&CyclotomicRing, &[true, false], 6);
    assert_eq!(small, Err(Error::EvaluationLimit(Some("max_work"))));
    let empty = TensorNetwork::new(CyclotomicRing, EuclideanSpace::new(2));
    assert_eq!(empty.contract(limits()).unwrap().data(), [C::ONE]);
    assert_eq!(empty.space().dimension(), 2);
    // Scalars need a site, and dense spiders need entries.
    let mut g = Graph::new(EuclideanSpace::new(2));
    assert!(TensorNetwork::from_graph(&g, limits()).is_ok());
    g.multiply_scalar(C::integer(2)).unwrap();
    let result = TensorNetwork::from_graph(&g, limits()).map(|_| ());
    assert_eq!(result, Err(Error::UnknownSite));
    let mut g = Graph::default();
    let site = g.space().standard_site().unwrap();
    let z = g.add_node(NodeKind::ZSpider, site, Some(P::ZERO)).unwrap();
    g.add_edge(z, z, EdgeKind::Plain).unwrap();
    let tiny = EvaluationLimits {
        max_entries: 3,
        ..limits()
    };
    let result = TensorNetwork::from_graph(&g, tiny).map(|_| ());
    assert_eq!(result, Err(Error::EvaluationLimit(Some("max_entries"))));
    // Distances that overflow are errors in costs and are avoided by placement.
    let mut space = EuclideanSpace::new(1);
    let mut site = |x: f64| space.add_site(Point::new(vec![x]).unwrap()).unwrap();
    let (far, near) = (site(f64::MAX), site(0.));
    site(-f64::MAX);
    let mut n = TensorNetwork::new(CyclotomicRing, space);
    let ids = [far, near, far].map(|s| n.add_tensor(s, eye.clone()).unwrap());
    n.bond(leg(ids[0], 0), leg(ids[1], 0)).unwrap();
    n.bond(leg(ids[1], 1), leg(ids[2], 0)).unwrap();
    assert_eq!(
        n.wire_cost(&EuclideanMetric).map(|_| ()),
        Err(Error::GeometryOverflow)
    );
    n.relocate(ids[2], near).unwrap();
    assert_eq!(
        improve_placement(&mut n, &[ids[1]], 5)
            .unwrap()
            .transport_count,
        1
    );
    assert_eq!(improve_placement(&mut n, &ids, 5).unwrap().value, 0.);
    assert_eq!(CyclotomicRing.integer(2), Ok(C::integer(2)));
}
