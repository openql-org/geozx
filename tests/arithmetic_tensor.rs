// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
#[path = "common/random.rs"]
mod random;
use geozx::{
    Cyclotomic8 as C, Error, EuclideanSpace, EvaluationLimits, Point, SiteId,
    algebra::ring::{CyclotomicRing, PrimeField, Ring},
    arithmetic_tensor::*,
    category::Functor,
    geometry::EuclideanMetric,
    representation::{BraidRepresentation, LinearContext, YangBaxterOperator},
    spectrum::SpectrumOptions,
    tensor_network::*,
    topology::{Braid, TopologyLimits},
};
use random::Random;

fn limits() -> EvaluationLimits {
    EvaluationLimits::default()
}
fn space(points: &[&[f64]]) -> (EuclideanSpace, Vec<SiteId>) {
    let mut space = EuclideanSpace::new(points[0].len());
    let sites = points
        .iter()
        .map(|p| space.add_site(Point::new(p.to_vec()).unwrap()).unwrap());
    let sites = sites.collect();
    (space, sites)
}
/// A product given by points and labels (dimension, point numbers).
fn product(points: &[&[f64]], labels: &[(usize, &[usize])]) -> LabelProduct {
    let (space, sites) = space(points);
    let label = |&(dimension, at): &(usize, &[usize])| SharedLabel {
        dimension,
        sites: at.iter().map(|&k| sites[k]).collect(),
    };
    LabelProduct::new(space, labels.iter().map(label).collect()).unwrap()
}
fn rationals(dimensions: &[usize], data: &[(i128, u32)]) -> Tensor<C> {
    let data = data.iter().map(|&(n, e)| C::new([n, 0, 0, 0], e)).collect();
    Tensor::new(dimensions.to_vec(), data).unwrap()
}
fn cuts(axes: usize) -> impl Iterator<Item = Vec<bool>> {
    (0..1usize << axes).map(move |cut| (0..axes).map(|j| cut >> j & 1 == 1).collect())
}
const LINE: &[&[f64]] = &[&[0.], &[1.]];

#[test]
fn weighted_lengths_are_half_perimeters() {
    let h = 3f64.sqrt() / 2.;
    let triangle: &[&[f64]] = &[&[0., 0.], &[1., 0.], &[0.5, h], &[0.5, 0.3]];
    let weight =
        |points, labels: &[(usize, &[usize])]| product(points, labels).weighted_length().unwrap();
    let near = |a: f64, b: f64| assert!((a - b).abs() < 1e-12, "{a} {b}");
    // A unit equilateral triangle has half-perimeter 3/2; an interior site adds nothing.
    near(weight(triangle, &[(2, &[0, 1, 2])]), 1.5);
    near(weight(triangle, &[(8, &[2, 0, 1, 3])]), 4.5);
    near(weight(triangle, &[(2, &[0, 1]), (4, &[1, 2])]), 3.);
    let square: &[&[f64]] = &[&[0., 0.], &[1., 1.], &[1., 0.], &[0., 1.], &[0., 0.]];
    near(weight(square, &[(2, &[0, 1, 2, 3, 4])]), 2.);
    // Coincident and collinear sites, one site, dimension one, and no label.
    assert_eq!(weight(square, &[(2, &[0, 4]), (2, &[1])]), 0.);
    let diagonal: &[&[f64]] = &[&[3., 4.], &[0., 0.], &[6., 8.]];
    near(weight(diagonal, &[(2, &[0, 1, 2])]), 10.);
    let stacked: &[&[f64]] = &[&[1., 2.], &[1., 2.], &[1., 2.]];
    assert_eq!(weight(stacked, &[(2, &[0, 1, 2])]), 0.);
    let line: &[&[f64]] = &[&[1.], &[5.], &[2.]];
    assert_eq!(weight(line, &[(4, &[0, 1, 2]), (1, &[0, 1])]), 8.);
    assert_eq!(weight(line, &[]), 0.);
}
#[test]
fn the_cut_rank_functional_of_a_product_is_its_weighted_length() {
    // Averaging widths of a planar convex set gives its perimeter (Cauchy's formula).
    let points: &[&[f64]] = &[&[0., 0.], &[2., 0.], &[2., 1.], &[0.5, 1.5]];
    for labels in [
        &[(2, &[0, 1, 2][..])][..],
        &[(3, &[0, 2]), (2, &[1, 3, 0])],
        &[(2, &[0, 1, 2, 3])],
        &[(2, &[0, 0, 3]), (2, &[1, 2])],
    ] {
        let y = product(points, labels);
        let weight = y.weighted_length().unwrap();
        for value in [
            place_and_estimate(&y, &CyclotomicRing),
            place_and_estimate(&y, &PrimeField::new(2).unwrap()),
        ] {
            assert!((value - weight).abs() < 1e-3, "{value} {weight}");
        }
    }
    let y = product(LINE, &[(3, &[0, 1]), (2, &[1, 0, 1])]);
    let value = place_and_estimate(&y, &CyclotomicRing);
    assert!((value - y.weighted_length().unwrap()).abs() < 1e-12);
}
fn place_and_estimate<R: Ring>(y: &LabelProduct, ring: &R) -> f64 {
    let tensor = y.tensor(ring, limits()).unwrap();
    let placed = y.place(ring, &tensor, limits()).unwrap();
    placed.estimate(SpectrumOptions::default()).unwrap().value
}
#[test]
fn cut_ranks_match_elimination_over_every_field() {
    let y = product(LINE, &[(2, &[0, 1, 0]), (3, &[1, 0]), (2, &[0])]);
    assert_eq!(y.labels().len(), 3);
    assert_eq!(y.axis_sites().len(), 6);
    assert_eq!(y.space().dimension(), 1);
    let exact = y.tensor(&CyclotomicRing, limits()).unwrap();
    assert_eq!(exact.dimensions(), [2, 2, 2, 3, 3, 2]);
    // One entry for each joint value of the labels.
    let ones = exact.data().iter().filter(|&&x| x == C::ONE).count();
    let zeros = exact.data().iter().filter(|&&x| x == C::ZERO).count();
    assert_eq!((ones, zeros), (12, 144 - 12));
    let field = PrimeField::new(2).unwrap();
    let reduced = y.tensor(&field, limits()).unwrap();
    for side in cuts(6) {
        let rank = y.cut_rank(&side).unwrap();
        let work = 1_000_000;
        assert_eq!(
            exact.flattening_rank(&CyclotomicRing, &side, work),
            Ok(rank)
        );
        assert_eq!(reduced.flattening_rank(&field, &side, work), Ok(rank));
    }
}
#[test]
fn both_errors_together_can_hide_the_identity_in_rank_one() {
    // Z = [[1, L], [1/L, 1]] has rank one with L = 2^l. The identity differs from it by
    // -L, divisible by L, and by -1/L, which is small.
    let y = product(LINE, &[(2, &[0, 1])]);
    for l in 1..12u32 {
        let z = rationals(&[2, 2], &[(1, 0), (1 << l, 0), (1, l), (1, 0)]);
        let g = rationals(&[2, 2], &[(0, 0), (-(1 << l), 0), (0, 0), (0, 0)]);
        let bound = y.two_error_bound(&z, &g, limits()).unwrap();
        // |E|^2 = 4^-l and |Y|^2 = 2.
        let expected = TwoErrorBound {
            denominator_bits: l,
            divisibility_bits: Some(l),
            error_ratio_squared: 0.5 * 0.25f64.powi(l as i32),
        };
        assert_eq!(bound, expected);
        let ranks = z.flattening_rank(&CyclotomicRing, &[true, false], 100);
        assert_eq!(ranks, Ok(1));
        // The bound 2 k <= 1 becomes sharp as l grows.
        let promised = 2. * bound.retained_rank_ratio();
        assert!(promised <= 1. && promised > 1. - 2. / f64::from(l));
        let functional = y.functional_lower_bound(&bound).unwrap().unwrap();
        assert!((functional - promised.log2()).abs() < 1e-12);
        assert!(functional <= 0.);
    }
}
#[test]
fn a_real_error_alone_and_a_divisible_error_alone_have_separate_bounds() {
    // Dropping one of four diagonal entries attains the real bound (1 - 1/4) 4 = 3.
    let y = product(LINE, &[(4, &[0, 1])]);
    let diagonal = |values: [i128; 4]| {
        let data: Vec<_> = (0..16)
            .map(|k| (if k % 5 == 0 { values[k / 5] } else { 0 }, 0))
            .collect();
        rationals(&[4, 4], &data)
    };
    let zero = diagonal([0; 4]);
    let bound = y
        .two_error_bound(&diagonal([1, 1, 1, 0]), &zero, limits())
        .unwrap();
    assert_eq!(
        (bound.divisibility_bits, bound.error_ratio_squared),
        (None, 0.25)
    );
    assert_eq!(4. * bound.retained_rank_ratio(), 3.);
    // An error as large as Y retains nothing.
    let bound = y.two_error_bound(&zero, &zero, limits()).unwrap();
    assert_eq!(bound.retained_rank_ratio(), 0.);
    assert_eq!(y.functional_lower_bound(&bound), Ok(None));
    // An even error with integral Z and E = 0 keeps the full rank: reduce modulo two.
    let bound = y
        .two_error_bound(
            &diagonal([3, -1, 5, 1]),
            &diagonal([-2, 2, -4, 0]),
            limits(),
        )
        .unwrap();
    assert_eq!(
        (bound.denominator_bits, bound.divisibility_bits),
        (0, Some(1))
    );
    assert_eq!(bound.retained_rank_ratio(), 1.);
    assert_eq!(y.functional_lower_bound(&bound), Ok(Some(2.)));
    // An odd or fractional G gives no arithmetic information.
    for (z, g) in [((0, 0), (1, 0)), ((1, 1), (1, 1))] {
        let one = product(LINE, &[(1, &[0, 1])]);
        let [z, g] = [z, g].map(|x| rationals(&[1, 1], &[x]));
        let bound = one.two_error_bound(&z, &g, limits()).unwrap();
        assert_eq!(bound.divisibility_bits, Some(0));
        assert_eq!(bound.error_ratio_squared, 0.);
        assert_eq!(bound.retained_rank_ratio(), 0.);
    }
}
#[test]
fn random_splittings_respect_the_bound_on_every_cut() {
    let mut random = Random(0x2545_f491_4f6c_dd1d);
    let y = product(
        &[&[0., 0.], &[1., 0.], &[0., 1.]],
        &[(2, &[0, 1, 2]), (2, &[0, 2])],
    );
    let exact = y.tensor(&CyclotomicRing, limits()).unwrap();
    let mut informative = 0;
    for case in 0..200u32 {
        let (q, b) = (1 + case % 5, case / 5 % 3);
        let (mut z, mut g) = (vec![], vec![]);
        for &entry in exact.data() {
            let divisible = C::integer((random.below(3) as i128 - 1) << q);
            // Few entries carry a real error, a multiple of 2^-b.
            let error = [0, 1, -1][if random.below(6) == 0 {
                random.below(3)
            } else {
                0
            }];
            let error = C::new([error, 0, 0, 0], b);
            let main = entry.checked_sub(divisible).unwrap();
            z.push(main.checked_sub(error).unwrap());
            g.push(divisible);
        }
        let [z, g] = [z, g].map(|data| Tensor::new(exact.dimensions().to_vec(), data).unwrap());
        let bound = y.two_error_bound(&z, &g, limits()).unwrap();
        assert!(bound.denominator_bits <= b && bound.divisibility_bits >= Some(q));
        let ratio = bound.retained_rank_ratio();
        for side in cuts(5) {
            let rank = z.flattening_rank(&CyclotomicRing, &side, 100_000).unwrap();
            assert!(rank as f64 >= ratio * y.cut_rank(&side).unwrap() as f64 - 1e-9);
        }
        if let Some(lower) = y.functional_lower_bound(&bound).unwrap() {
            let placed = y.place(&CyclotomicRing, &z, limits()).unwrap();
            let value = placed.estimate(SpectrumOptions::default()).unwrap().value;
            assert!(value >= lower - 1e-3);
            informative += usize::from(lower > 0.);
        }
    }
    assert!(informative > 0);
}
#[test]
fn swap_braids_are_products_of_wires() {
    // Strand positions at integers; inputs and outputs share the sites of the strands.
    let points: &[&[f64]] = &[&[0.], &[1.], &[2.]];
    let context = LinearContext::new(CyclotomicRing, 2, limits()).unwrap();
    let functor = BraidRepresentation::new(YangBaxterOperator::swap(&context).unwrap(), context);
    let braid = Braid::new(3, &[1, 2], &TopologyLimits::default()).unwrap();
    let map = functor.map(&braid).unwrap();
    // The first strand moves to the last position and the others move left by one.
    let wires = product(points, &[(2, &[2, 0]), (2, &[0, 1]), (2, &[1, 2])]);
    assert_eq!(wires.weighted_length(), Ok(4.));
    let (space, sites) = space(points);
    let axes = [&sites[..], &sites[..]].concat();
    let placed = geozx::spectrum::PlacedState::from_tensor(
        &CyclotomicRing,
        map.tensor(),
        space.clone(),
        axes,
        limits(),
    );
    let value = placed.unwrap().estimate(SpectrumOptions::default());
    assert_eq!(value.unwrap().value, 4.);
    // The same wires as a network have the same cost.
    let mut network = TensorNetwork::new(CyclotomicRing, space);
    let one = rationals(&[2, 2], &[(1, 0), (0, 0), (0, 0), (1, 0)]);
    for label in wires.labels() {
        let [a, b] = [0, 1].map(|k| network.add_tensor(label.sites[k], one.clone()).unwrap());
        let leg = |tensor| Leg { tensor, axis: 1 };
        network.bond(leg(a), leg(b)).unwrap();
        for tensor in [a, b] {
            network.open(Leg { tensor, axis: 0 }).unwrap();
        }
    }
    assert_eq!(network.wire_cost(&EuclideanMetric).unwrap().value, 4.);
    assert_eq!(
        network.contract(limits()),
        wires.tensor(&CyclotomicRing, limits())
    );
}
#[test]
fn invalid_products_and_limits_are_typed() {
    let (line, sites) = space(LINE);
    let new = |dimension, sites: Vec<SiteId>| {
        LabelProduct::new(line.clone(), vec![SharedLabel { dimension, sites }]).map(|_| ())
    };
    assert_eq!(new(2, sites.clone()), Ok(()));
    assert_eq!(new(0, sites.clone()), Err(Error::ShapeMismatch));
    assert_eq!(new(2, vec![]), Err(Error::ShapeMismatch));
    let (_, foreign) = space(&[&[0.], &[1.], &[2.]]);
    assert_eq!(new(2, foreign), Err(Error::UnknownSite));

    let y = product(LINE, &[(2, &[0, 1])]);
    for side in [&[true][..], &[true, false, true]] {
        assert_eq!(y.cut_rank(side), Err(Error::InvalidCut));
    }
    let tight = |max_entries| EvaluationLimits {
        max_entries,
        ..limits()
    };
    assert!(y.tensor(&CyclotomicRing, tight(4)).is_ok());
    let short = y.tensor(&CyclotomicRing, tight(3));
    assert_eq!(short, Err(Error::EvaluationLimit(Some("max_entries"))));
    let huge = product(LINE, &[(usize::MAX, &[0, 1]), (2, &[0, 1])]);
    let rank = huge.cut_rank(&[true, false, true, false]);
    assert_eq!(rank, Err(Error::EvaluationLimit(None)));

    let one = rationals(&[2, 2], &[(1, 0), (0, 0), (0, 0), (1, 0)]);
    let flat = rationals(&[4], &[(1, 0); 4]);
    let shape = Err(Error::ShapeMismatch);
    assert_eq!(y.two_error_bound(&flat, &one, limits()), shape);
    assert_eq!(y.two_error_bound(&one, &flat, limits()), shape);
    let placed = y.place(&CyclotomicRing, &flat, limits()).map(|_| ());
    assert_eq!(placed, Err(Error::ShapeMismatch));
    // sqrt(2) and other irrational or complex values have no dyadic valuation here.
    let phase = Tensor::new(vec![2, 2], vec![C::omega(1); 4]).unwrap();
    let unsupported = Err(Error::UnsupportedCoefficient);
    assert_eq!(y.two_error_bound(&phase, &one, limits()), unsupported);
    assert_eq!(y.two_error_bound(&one, &phase, limits()), unsupported);

    // Wires work in any dimension; hulls of more sites only up to the plane.
    let solid: &[&[f64]] = &[&[0., 0., 0.], &[1., 2., 2.], &[1., 0., 0.]];
    let wire = product(solid, &[(4, &[0, 1])]);
    assert_eq!(wire.weighted_length(), Ok(6.));
    let dimension = Error::DimensionMismatch {
        expected: 2,
        actual: 3,
    };
    let copied = product(solid, &[(2, &[0, 1, 2])]).weighted_length();
    assert_eq!(copied, Err(dimension.clone()));
    let bound = y.two_error_bound(&one, &one, limits()).unwrap();
    assert_eq!(wire.functional_lower_bound(&bound), Err(dimension));
    // Coordinate differences and sums outside the range of f64.
    let far = f64::MAX;
    let wide: &[&[f64]] = &[&[far, 0.], &[-far, 0.], &[0., far]];
    let overflow = Err(Error::GeometryOverflow);
    let hull = product(wide, &[(2, &[0, 1, 2])]).weighted_length();
    assert_eq!(hull, overflow);
    let long: &[&[f64]] = &[&[0.], &[far]];
    assert_eq!(product(long, &[(4, &[0, 1])]).weighted_length(), overflow);
}
