// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
#[path = "common/random.rs"]
mod random;
use geozx::{
    Cyclotomic8 as C, Error, EuclideanSpace, EvaluationLimits, Point, SiteId,
    algebra::{
        presentation::Presentation,
        ring::{CyclotomicRing, PrimeField, Ring},
    },
    category::*,
    circuit::Gate,
    geometry::EuclideanMetric,
    program::{Program, ProgramLimits},
    representation::*,
    spectrum::{IntegrationMethod, PlacedState, SpectrumOptions},
    tensor_network::*,
    topology::*,
};
use random::Random;
use std::{collections::BTreeMap, sync::LazyLock};

static CENSUS: LazyLock<BinaryYangBaxterCensus> =
    LazyLock::new(|| binary_yang_baxter_census(1 << 16).unwrap());

fn limits() -> EvaluationLimits {
    EvaluationLimits::default()
}
fn context<R: Ring + Clone + PartialEq>(ring: R, dimension: usize) -> LinearContext<R> {
    LinearContext::new(ring, dimension, limits()).unwrap()
}
fn prime(p: u32) -> PrimeField {
    PrimeField::new(p).unwrap()
}
fn braid(n: usize, word: &[i64]) -> Braid {
    Braid::new(n, word, &TopologyLimits::default()).unwrap()
}
fn closure(braid: &Braid) -> LinkDiagram {
    LinkDiagram::closure(braid, &TopologyLimits::default()).unwrap()
}
/// Braid relation written as sums over indices, without matrix products or ranks.
fn satisfies_braid_relation(mask: u16) -> bool {
    let r = |i, j, k, l| mask >> (4 * (2 * i + j) + 2 * k + l) & 1;
    let bits = |n: usize| (n >> 2 & 1, n >> 1 & 1, n & 1);
    (0..64).all(|n| {
        let ((a, b, c), (x, y, z)) = (bits(n >> 3), bits(n & 7));
        let mut difference = 0;
        for (p, q, s) in (0..8).map(bits) {
            // R12 R23 R12 sums over the outputs p, q of the first map and s of the second.
            difference ^= r(a, b, p, q) & r(q, c, s, z) & r(p, s, x, y);
            difference ^= r(b, c, p, q) & r(a, p, x, s) & r(s, q, y, z);
        }
        difference == 0
    })
}

#[test]
fn census_lists_exactly_the_invertible_solutions() {
    // |GL_4(F_2)| = (16 - 1)(16 - 2)(16 - 4)(16 - 8).
    assert_eq!(CENSUS.invertible, 15 * 14 * 12 * 8);
    // Independent route: the relation as index sums, then a verified general operator.
    let mut accepted = vec![];
    let mut singular = 0;
    for mask in (0..=u16::MAX).filter(|&mask| satisfies_braid_relation(mask)) {
        match binary_yang_baxter_operator(mask, limits()) {
            Ok(_) => accepted.push(mask),
            Err(error) => {
                assert_eq!(error, Error::InvalidUnit);
                singular += 1;
            }
        }
    }
    assert_eq!(CENSUS.solutions, accepted);
    assert_eq!(accepted.len(), 49);
    // Zero satisfies the relation but has no inverse.
    assert!(singular > 0 && satisfies_braid_relation(0));
    let bad = |mask| binary_yang_baxter_operator(mask, limits()).map(|_| ());
    assert_eq!(bad(0), Err(Error::InvalidUnit));
    // 1248 is a permutation matrix that is not a solution.
    assert_eq!(bad(0x1248), Err(Error::InvalidYangBaxterOperator));
    let short = binary_yang_baxter_census((1 << 16) - 1);
    assert_eq!(short, Err(Error::EvaluationLimit(Some("max_candidates"))));
}
#[test]
fn gauge_orbits_partition_the_solutions_and_keep_flattening_ranks() {
    let field = context(prime(2), 2);
    let gauge: Vec<_> = (0..16u64)
        .map(|m| [m & 1, m >> 1 & 1, m >> 2 & 1, m >> 3 & 1])
        .filter(|[a, b, c, d]| (a * d + b * c) % 2 == 1)
        .map(|g| LinearMap::new(1, 1, &g, &field).unwrap())
        .collect();
    assert_eq!(gauge.len(), 6);
    let mut sizes = BTreeMap::new();
    let mut profiles = BTreeMap::new();
    let mut covered: Vec<u16> = vec![];
    for orbit in &CENSUS.orbits {
        assert_eq!(orbit.members.len() * orbit.stabilizer_order, gauge.len());
        *sizes.entry(orbit.members.len()).or_insert(0) += 1;
        covered.extend(&orbit.members);
        let operators = orbit.members.iter().map(|&mask| {
            let operator = binary_yang_baxter_operator(mask, limits()).unwrap();
            (mask, operator)
        });
        let operators: Vec<_> = operators.collect();
        let first = &operators[0].1;
        let profile = first.forward().flattening_profile(1000).unwrap();
        for (_, operator) in &operators {
            let other = operator.forward().flattening_profile(1000).unwrap();
            assert_eq!(other, profile);
        }
        *profiles.entry(profile).or_insert(0) += operators.len();
        // General basis changes give the same orbit and stabilizer.
        let mut fixed = 0;
        let mut reached = vec![];
        for g in &gauge {
            let image = first.change_basis(g, &field).unwrap();
            fixed += usize::from(image.forward() == first.forward());
            let known = operators
                .iter()
                .find(|(_, o)| o.forward() == image.forward());
            reached.push(known.unwrap().0);
        }
        reached.sort();
        reached.dedup();
        assert_eq!(
            (reached, fixed),
            (orbit.members.clone(), orbit.stabilizer_order)
        );
    }
    covered.sort();
    assert_eq!(covered, CENSUS.solutions);
    // Finite exhaustive counts, confirmed by a separate enumeration with index sums and
    // row-span sizes instead of elimination.
    assert_eq!(sizes, BTreeMap::from([(1, 2), (2, 4), (3, 11), (6, 1)]));
    let expected = [
        ([4, 1, 4], 1),
        ([4, 2, 4], 6),
        ([4, 4, 1], 18),
        ([4, 4, 2], 12),
        ([4, 4, 3], 12),
    ];
    assert_eq!(profiles, BTreeMap::from(expected));
}
#[test]
fn swap_traces_count_link_components() {
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    for d in 1..4usize {
        let base = context(CyclotomicRing, d);
        let functor = BraidRepresentation::new(YangBaxterOperator::swap(&base).unwrap(), base);
        let trace = |b: &Braid| functor.map(b).unwrap().trace().unwrap();
        for (word, components) in [(&[][..], 2), (&[1, 1], 2), (&[1, 1, 1], 1), (&[-1], 1)] {
            let expected = C::integer((d as i128).pow(components));
            assert_eq!(trace(&braid(2, word)), expected);
        }
        for length in 0..6 {
            let word: Vec<i64> = (0..length)
                .map(|_| [1, 2, -1, -2][random.below(4)])
                .collect();
            let b = braid(3, &word);
            let expected = C::integer((d as i128).pow(closure(&b).components() as u32));
            assert_eq!(trace(&b), expected);
            // Both Markov moves.
            for sign in [1, -1] {
                let conjugated = [&[sign], &word[..], &[-sign]].concat();
                assert_eq!(trace(&braid(3, &conjugated)), expected);
                if d < 3 {
                    let stabilized = [&word[..], &[3 * sign]].concat();
                    assert_eq!(trace(&braid(4, &stabilized)), expected);
                }
            }
        }
    }
    // Over F_2 the value for d = 2 is zero, not the integer 2.
    let binary = context(prime(2), 2);
    let functor = BraidRepresentation::new(YangBaxterOperator::swap(&binary).unwrap(), binary);
    assert_eq!(functor.map(&braid(2, &[1])).unwrap().trace(), Ok(0));
}
#[test]
fn swap_agrees_with_its_zx_evaluation() {
    let base = context(CyclotomicRing, 2);
    let linear = BraidRepresentation::new(YangBaxterOperator::swap(&base).unwrap(), base);
    let cnot = |control, target| Gate::Cnot { control, target };
    let gates = vec![cnot(0, 1), cnot(1, 0), cnot(0, 1)];
    let programs = ProgramLimits::default();
    let program = Program::new(2, gates, programs).unwrap();
    let semantics = ProgramSemantics::default();
    let operator = YangBaxterOperator::new(program.clone(), program, &programs, |a, b| {
        Ok(semantics.map(a)? == semantics.map(b)?)
    });
    let gates = BraidRepresentation::new(operator.unwrap(), programs);
    let images = [&[1, 2, 1], &[2, 1, 2]].map(|word| {
        let b = braid(3, word);
        let matrix = semantics.map(&gates.map(&b).unwrap()).unwrap();
        let map = linear.map(&b).unwrap();
        assert_eq!(matrix.data(), map.tensor().data());
        map
    });
    assert_eq!(images[0], images[1]);
}
#[test]
fn linear_maps_form_a_checked_monoidal_category() {
    let c = context(prime(5), 2);
    assert_eq!((c.ring(), c.dimension()), (&prime(5), 2));
    assert_eq!(c.limits().max_edges, 128);
    let map = |i, o, data: &[u64]| LinearMap::new(i, o, data, &c).unwrap();
    // Residues are canonical, so equality is equality in F_5.
    let a = map(1, 1, &[1, 2, 3, 9]);
    assert_eq!(a, map(1, 1, &[6, 7, 8, 4]));
    let b = map(1, 1, &[0, 1, 1, 1]);
    // [[1,2],[3,4]] [[0,1],[1,1]] = [[2,3],[4,7]].
    assert_eq!(a.after(&b, &c).unwrap(), map(1, 1, &[2, 3, 4, 2]));
    // det = -2 = 3 and 3^-1 = 2, so the inverse is 2 [[4,-2],[-3,1]].
    let inverse = a.inverse(&c).unwrap();
    assert_eq!(inverse, map(1, 1, &[3, 1, 4, 2]));
    // A zero in the first pivot position needs a row exchange.
    assert_eq!(b.inverse(&c).unwrap(), map(1, 1, &[4, 1, 1, 0]));
    // Rectangular maps: a row beside a column is an outer product.
    let row = map(1, 0, &[1, 2]);
    let column = map(0, 1, &[3, 4]);
    assert_eq!(row.after(&column, &c).unwrap(), map(0, 0, &[1]));
    let outer = column.beside(&row, &c).unwrap();
    assert_eq!(outer, map(1, 1, &[3, 1, 4, 3]));
    assert_eq!(outer, column.after(&row, &c).unwrap());
    assert_eq!((row.source(), row.target()), (1, 0));
    // [[1,2],[3,4]] (x) [1,2], with the left factor most significant.
    let mixed = a.beside(&row, &c).unwrap();
    assert_eq!(mixed, map(2, 1, &[1, 2, 2, 4, 3, 1, 4, 3]));
    // Interchange and the unit.
    let both = a.beside(&b, &c).unwrap();
    let one = LinearMap::identity(&1, &c).unwrap();
    let left = a.beside(&one, &c).unwrap();
    let right = one.beside(&b, &c).unwrap();
    assert_eq!(left.after(&right, &c).unwrap(), both);
    let unit = LinearMap::identity(&0, &c).unwrap();
    assert_eq!(a.beside(&unit, &c).unwrap(), a);
    // Swap is natural and has the profile (d^2, d^2, 1); the identity has (d^2, 1, d^2).
    let swap = LinearMap::swap(&c).unwrap();
    let slid = b.beside(&a, &c).unwrap().after(&swap, &c).unwrap();
    assert_eq!(swap.after(&both, &c).unwrap(), slid);
    for d in 1..4 {
        let c = context(prime(3), d);
        let two = LinearMap::identity(&2, &c).unwrap();
        let swap = LinearMap::swap(&c).unwrap();
        let square = d * d;
        let profile = |map: &LinearMap<_>| map.flattening_profile(10_000).unwrap();
        assert_eq!(profile(&two), [square, 1, square]);
        assert_eq!(profile(&swap), [square, square, 1]);
    }
}
#[test]
fn invalid_maps_and_exhausted_limits_are_typed() {
    let c = context(prime(5), 2);
    let shape = Err(Error::ShapeMismatch);
    let boundary = Err(Error::BoundaryTypeMismatch);
    let limit = |name| Err(Error::EvaluationLimit(name));
    let zero = LinearContext::new(prime(5), 0, limits());
    assert_eq!(zero.map(|_| ()), shape);
    assert_eq!(LinearMap::new(1, 1, &[1, 2, 3], &c).map(|_| ()), shape);
    let one = LinearMap::identity(&1, &c).unwrap();
    let two = LinearMap::identity(&2, &c).unwrap();
    let row = LinearMap::new(1, 0, &[1, 2], &c).unwrap();
    assert_eq!(one.after(&two, &c).map(|_| ()), boundary);
    assert_eq!(row.trace().map(|_| ()), boundary);
    assert_eq!(row.inverse(&c).map(|_| ()), boundary);
    assert_eq!(one.flattening_profile(1000).map(|_| ()), boundary);
    let singular = LinearMap::new(1, 1, &[1, 2, 2, 4], &c).unwrap();
    assert_eq!(singular.inverse(&c), Err(Error::InvalidUnit));
    // Neither the characteristic nor the dimension may change inside an operation.
    for other in [context(prime(7), 2), context(prime(5), 3)] {
        let foreign = LinearMap::identity(&1, &other).unwrap();
        assert_eq!(one.after(&foreign, &c).map(|_| ()), boundary);
        assert_eq!(foreign.beside(&one, &c).map(|_| ()), boundary);
        assert_eq!(foreign.inverse(&c).map(|_| ()), boundary);
    }
    let swap = YangBaxterOperator::swap(&c).unwrap();
    assert_eq!(swap.change_basis(&two, &c).map(|_| ()), boundary);
    let bad = swap.change_basis(&singular, &c).map(|_| ());
    assert_eq!(bad, Err(Error::InvalidUnit));

    let tight = |max_edges, max_entries, max_work| {
        let limits = EvaluationLimits {
            max_edges,
            max_entries,
            max_work,
        };
        LinearContext::new(prime(5), 2, limits).unwrap()
    };
    // Products of 2 by 2 matrices use 4 * 2 multiplications, elimination 2 * 2 * 4.
    assert!(one.after(&one, &tight(2, 4, 8)).is_ok());
    assert_eq!(
        one.after(&one, &tight(2, 4, 7)).map(|_| ()),
        limit(Some("max_work"))
    );
    assert!(one.inverse(&tight(2, 4, 16)).is_ok());
    assert_eq!(
        one.inverse(&tight(2, 4, 15)).map(|_| ()),
        limit(Some("max_work"))
    );
    assert!(one.beside(&one, &tight(4, 16, 16)).is_ok());
    for (short, name) in [
        (tight(3, 16, 16), "max_edges"),
        (tight(4, 15, 16), "max_entries"),
        (tight(4, 16, 15), "max_work"),
    ] {
        assert_eq!(one.beside(&one, &short).map(|_| ()), limit(Some(name)));
    }
    assert_eq!(
        LinearMap::identity(&usize::MAX, &c).map(|_| ()),
        limit(Some("max_edges"))
    );
}
/// A line with sites at 0 and 1.
fn line() -> (EuclideanSpace, [SiteId; 2]) {
    let mut space = EuclideanSpace::new(1);
    let sites = [0., 1.].map(|x| space.add_site(Point::new(vec![x]).unwrap()).unwrap());
    (space, sites)
}
/// Value on the line of an operator with legs (i, j, k, l) at the given sites.
fn functional<R: Ring + Clone + PartialEq>(
    context: &LinearContext<R>,
    map: &LinearMap<R>,
    legs: [usize; 4],
) -> f64 {
    let (space, sites) = line();
    let sites = legs.map(|k| sites[k]).to_vec();
    let placed = PlacedState::from_tensor(context.ring(), map.tensor(), space, sites, limits());
    let estimate = placed.unwrap().estimate(SpectrumOptions::default());
    let estimate = estimate.unwrap();
    assert_eq!(estimate.method, IntegrationMethod::Line);
    estimate.value
}
/// Two wires joining the legs as the identity or the swap does: contracted tensor and
/// realization cost.
fn wires<R: Ring + Clone + PartialEq>(
    context: &LinearContext<R>,
    crossed: bool,
    legs: [usize; 4],
) -> (Tensor<R::Element>, f64) {
    let (space, sites) = line();
    let mut network = TensorNetwork::new(context.ring().clone(), space);
    let one = LinearMap::identity(&1, context).unwrap();
    let ends = legs.map(|k| network.add_tensor(sites[k], one.tensor().clone()).unwrap());
    let leg = |k: usize, axis| Leg {
        tensor: ends[k],
        axis,
    };
    for output in [0, 1] {
        let input = 2 + if crossed { 1 - output } else { output };
        network.bond(leg(output, 1), leg(input, 0)).unwrap();
    }
    for k in 0..4 {
        network.open(leg(k, usize::from(k > 1))).unwrap();
    }
    let cost = network.wire_cost(&EuclideanMetric).unwrap();
    (network.contract(limits()).unwrap(), cost.value)
}
fn check_placement<R: Ring + Clone + PartialEq>(ring: R) {
    // A cut separating both ends of a wire of dimension two contributes one. Two unit
    // wires crossing the only gap give 2, and no crossing wire gives 0.
    let c = context(ring, 2);
    let identity = LinearMap::identity(&2, &c).unwrap();
    let swap = LinearMap::swap(&c).unwrap();
    for (legs, expected) in [
        ([0, 0, 1, 1], [2., 2.]),
        ([0, 1, 0, 1], [0., 2.]),
        ([0, 1, 1, 0], [2., 0.]),
    ] {
        for (map, crossed, value) in [(&identity, false, expected[0]), (&swap, true, expected[1])] {
            let (tensor, cost) = wires(&c, crossed, legs);
            assert!(tensor == *map.tensor());
            assert_eq!(functional(&c, map, legs), value);
            // The bound is attained by this realization, but the two are separate values.
            assert_eq!(cost, value);
        }
    }
}
#[test]
fn placed_operators_have_the_cut_rank_of_their_wires() {
    check_placement(prime(2));
    check_placement(CyclotomicRing);
    // Every solution is invertible, so separating outputs from inputs always gives 2.
    let binary = context(prime(2), 2);
    for orbit in &CENSUS.orbits {
        let operator = binary_yang_baxter_operator(orbit.members[0], limits()).unwrap();
        let map = operator.forward();
        assert_eq!(functional(&binary, map, [0, 0, 1, 1]), 2.);
        // The other two pairings are the remaining flattening ranks.
        let [_, straight, crossed] = map.flattening_profile(1000).unwrap();
        let across = functional(&binary, map, [0, 1, 0, 1]);
        assert_eq!(across, (straight as f64).log2());
        let across = functional(&binary, map, [0, 1, 1, 0]);
        assert_eq!(across, (crossed as f64).log2());
    }
    let (space, [origin, _]) = line();
    let place = |data: Vec<u64>, sites| {
        let tensor = Tensor::new(vec![2, 2], data).unwrap();
        let placed = PlacedState::from_tensor(&prime(2), &tensor, space.clone(), sites, limits());
        placed.map(|_| ())
    };
    let zero = place(vec![0; 4], vec![origin; 2]);
    assert_eq!(zero, Err(Error::InvalidTensorNetwork));
    // Components are residues: 5, 10 and 15 are also zero modulo 5.
    let tensor = Tensor::new(vec![2, 2], vec![5, 10, 0, 15]).unwrap();
    let sites = vec![origin; 2];
    let zero = PlacedState::from_tensor(&prime(5), &tensor, space.clone(), sites, limits());
    assert_eq!(zero.map(|_| ()), Err(Error::InvalidTensorNetwork));
    let missing = place(vec![1; 4], vec![origin]);
    assert_eq!(missing, Err(Error::ShapeMismatch));
}
#[test]
fn knot_groups_have_the_known_numbers_of_sl2_points() {
    // The unknot group Z gives |SL_2|. Z^2 gives |SL_2| times the number of conjugacy
    // classes, which is 3 for p = 2 and p + 4 for odd p. The trefoil values count pairs
    // with ABA = BAB by a separate enumeration.
    let limit = 100_000_000;
    let topology = TopologyLimits::default();
    for (p, order, classes, trefoil) in [(2, 6, 3, 12), (3, 24, 7, 72), (5, 120, 9, 720)] {
        let field = prime(p);
        for (n, word, expected) in [
            (1, &[][..], order),
            (2, &[1], order),
            (2, &[], order * order),
            (2, &[1, 1], order * classes),
            (2, &[1, 1, 1], trefoil),
            (2, &[-1, -1, -1], trefoil),
        ] {
            let b = braid(n, word);
            let artin = artin_group(&b, &topology).unwrap();
            assert_eq!(artin.count_sl2_homomorphisms(&field, limit), Ok(expected));
            // Three generators at p = 5 would test 120^3 assignments.
            let wirtinger = wirtinger_group(&closure(&b)).unwrap();
            if p < 5 || wirtinger.generators() < 3 {
                let count = wirtinger.count_sl2_homomorphisms(&field, limit);
                assert_eq!(count, Ok(expected));
            }
        }
    }
    // SL_2(F_2) is the symmetric group on three points.
    for word in [
        &[1, -2, 1, -2][..],
        &[1, 2],
        &[1, 1, 2, 2],
        &[1, 1, 1, 2, -1, 2],
    ] {
        let group = artin_group(&braid(3, word), &topology).unwrap();
        assert_eq!(
            group.count_sl2_homomorphisms(&prime(2), limit),
            group.count_symmetric_homomorphisms(3, limit)
        );
    }
}
#[test]
fn homomorphism_counts_check_their_work_first() {
    let limit = |name| Err(Error::TopologyLimit(name));
    let free = |n| Presentation::new(n, vec![]).unwrap();
    // One unit for each of the 24 assignments.
    assert_eq!(free(1).count_sl2_homomorphisms(&prime(3), 24), Ok(24));
    assert_eq!(
        free(1).count_sl2_homomorphisms(&prime(3), 23),
        limit(Some("max_work"))
    );
    // Listing the group counts even if there is only one assignment.
    assert_eq!(free(0).count_sl2_homomorphisms(&prime(3), 24), Ok(1));
    assert_eq!(
        free(0).count_sl2_homomorphisms(&prime(3), 23),
        limit(Some("max_work"))
    );
    assert_eq!(
        free(0).count_symmetric_homomorphisms(12, 1000),
        limit(Some("max_work"))
    );
    // p^3 does not fit in 64 bits.
    let large = prime(4_294_967_291);
    assert_eq!(
        free(1).count_sl2_homomorphisms(&large, usize::MAX),
        limit(None)
    );
}
