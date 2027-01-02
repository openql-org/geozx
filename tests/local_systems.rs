// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project
use geozx::{
    Cyclotomic8 as C, EdgeKind, Error, EuclideanSpace, EvaluationLimits, Graph, NodeKind, Point,
    RationalPhase,
    algebra::{
        rational::{Rational, RationalField},
        ring::{CyclotomicRing, PrimeField, Ring},
    },
    arithmetic_curve::*,
    category::{Functor, Monoidal, Morphism, ProgramSemantics},
    circuit::Gate,
    numeric::Complex64,
    program::{Program, ProgramLimits},
    representation::{BraidRepresentation, LinearContext, LinearMap, YangBaxterOperator},
    simplify::{SimplifyOptions, simplify},
    topology::{Braid, TopologyLimits},
};
#[path = "common/random.rs"]
mod random;
use random::Random;

type Q = RationalField;
fn limits() -> EvaluationLimits {
    EvaluationLimits {
        max_edges: 4096,
        max_entries: 1 << 16,
        max_work: 20_000_000,
    }
}
fn context<R: Ring + Clone + PartialEq>(ring: R, dimension: usize) -> LinearContext<R> {
    LinearContext::new(ring, dimension, limits()).unwrap()
}
fn q(n: i128, d: i128) -> Rational {
    Rational::new(n, d).unwrap()
}
fn integers(values: &[i128]) -> Vec<Rational> {
    values.iter().map(|&n| q(n, 1)).collect()
}
fn braid(strands: usize, word: &[i64]) -> Braid {
    Braid::new(strands, word, &TopologyLimits::default()).unwrap()
}
fn complex(re: f64, im: f64) -> Complex64 {
    Complex64::new(re, im).unwrap()
}
fn near(a: Complex64, b: Complex64, tolerance: f64) {
    let distance = (a.re - b.re).hypot(a.im - b.im);
    assert!(
        distance <= tolerance * (1. + b.re.hypot(b.im)),
        "{a:?} {b:?}"
    );
}
fn swap_representation(dimension: usize) -> BraidRepresentation<LinearMap<Q>> {
    let c = context(RationalField, dimension);
    BraidRepresentation::new(YangBaxterOperator::swap(&c).unwrap(), c)
}
/// The permutation matrix of sheets on a module of rank `images.len()`.
fn permutation(images: &[usize]) -> Monodromy<Q> {
    let n = images.len();
    let mut data = vec![Rational::ZERO; n * n];
    for (column, &row) in images.iter().enumerate() {
        data[row * n + column] = Rational::ONE;
    }
    let c = context(RationalField, n);
    Monodromy::unitary(LinearMap::new(1, 1, &data, &c).unwrap(), &c).unwrap()
}
/// The orbit over p for the field Q.
fn orbit(prime: u32) -> ClosedOrbit {
    AbelianField::rationals()
        .orbits_over(prime)
        .unwrap()
        .remove(0)
}
fn at<R: Ring>(ring: &R, polynomial: &[R::Element], z: &R::Element) -> R::Element {
    let zero = ring.integer(0).unwrap();
    polynomial.iter().rev().fold(zero, |sum, c| {
        ring.add(&ring.mul(&sum, z).unwrap(), c).unwrap()
    })
}
/// det(1 - z A) as a sum over permutations.
fn leibniz<R: Ring>(ring: &R, a: &[R::Element], n: usize, z: &R::Element) -> R::Element {
    fn extend<R: Ring>(ring: &R, m: &[R::Element], n: usize, used: &[usize]) -> R::Element {
        let row = used.len();
        if row == n {
            return ring.integer(1).unwrap();
        }
        let mut total = ring.integer(0).unwrap();
        for column in (0..n).filter(|c| !used.contains(c)) {
            let inversions = used.iter().filter(|&&c| c > column).count();
            let sign = ring
                .integer(if inversions % 2 == 0 { 1 } else { -1 })
                .unwrap();
            let rest = extend(ring, m, n, &[used, &[column]].concat());
            let term = ring.mul(&ring.mul(&sign, &m[row * n + column]).unwrap(), &rest);
            total = ring.add(&total, &term.unwrap()).unwrap();
        }
        total
    }
    let minus = ring.mul(&ring.integer(-1).unwrap(), z).unwrap();
    let entries = a.iter().enumerate().map(|(k, x)| {
        let unit = ring.integer(i128::from(k / n == k % n)).unwrap();
        ring.add(&unit, &ring.mul(&minus, x).unwrap()).unwrap()
    });
    extend(ring, &entries.collect::<Vec<_>>(), n, &[])
}
/// Compare the polynomial with determinants, and trace powers with matrix powers.
fn check_polynomial<R>(c: &LinearContext<R>, data: &[R::Element], points: &[R::Element])
where
    R: Ring + Clone + PartialEq,
    R::Element: std::fmt::Debug,
{
    let (ring, n) = (c.ring(), c.dimension());
    let a = LinearMap::new(1, 1, data, c).unwrap();
    let polynomial = a.characteristic_polynomial(c).unwrap();
    assert_eq!(polynomial.len(), n + 1);
    for z in points {
        assert_eq!(at(ring, &polynomial, z), leibniz(ring, data, n, z));
    }
    let mut power = LinearMap::identity(&1, c).unwrap();
    for trace in a.trace_powers(n + 3, c).unwrap() {
        assert_eq!(trace, power.trace().unwrap());
        power = a.after(&power, c).unwrap();
    }
}

#[test]
fn polynomials_agree_with_determinants_and_matrix_powers() {
    let mut random = Random(0x2545_f491_4f6c_dd1d);
    for n in 1..=5 {
        for _ in 0..8 {
            let mut entries = |m: usize| -> Vec<i128> {
                (0..n * n).map(|_| random.below(m) as i128 - 2).collect()
            };
            let numerators = entries(5);
            let fractions: Vec<_> = numerators.iter().map(|&x| q(x, 2)).collect();
            // More than n points determine a polynomial of degree n.
            let points: Vec<_> = (-3..=3).map(|k| q(k, 1)).collect();
            check_polynomial(&context(RationalField, n), &fractions, &points);
            // In characteristic two Newton's identities do not give the polynomial from the
            // traces, but the traces from the polynomial.
            for p in [2, 7] {
                let field = PrimeField::new(p).unwrap();
                let data: Vec<_> = numerators
                    .iter()
                    .map(|&x| field.integer(x).unwrap())
                    .collect();
                let points: Vec<_> = (0..u64::from(p)).collect();
                check_polynomial(&context(field, n), &data, &points);
            }
            let coefficients = entries(5);
            let data: Vec<_> = (0..n * n)
                .map(|k| C::new([numerators[k], coefficients[k], 0, 1], 1))
                .collect();
            let points: Vec<_> = (0..6).map(|k| C::new([k, 1, 0, 0], 0)).collect();
            check_polynomial(&context(CyclotomicRing, n), &data, &points);
        }
    }
}
#[test]
fn polynomial_limits_and_shapes_are_checked() {
    let c = context(RationalField, 2);
    let row = LinearMap::new(1, 0, &integers(&[1, 2]), &c).unwrap();
    let boundary = Err(Error::BoundaryTypeMismatch);
    assert_eq!(row.characteristic_polynomial(&c), boundary);
    let one = LinearMap::identity(&1, &c).unwrap();
    assert_eq!(
        one.characteristic_polynomial(&context(RationalField, 3)),
        boundary
    );
    let tight = |max_work| {
        let limits = EvaluationLimits {
            max_work,
            ..limits()
        };
        LinearContext::new(RationalField, 2, limits).unwrap()
    };
    assert_eq!(
        one.characteristic_polynomial(&tight(16)).unwrap(),
        integers(&[1, -2, 1])
    );
    let limit = Err(Error::EvaluationLimit(Some("max_work")));
    assert_eq!(one.characteristic_polynomial(&tight(15)), limit);
    // Three coefficients for every power.
    assert_eq!(one.trace_powers(5, &tight(16)).unwrap(), integers(&[2; 6]));
    assert_eq!(one.trace_powers(6, &tight(16)), limit);
}
#[test]
fn braids_act_through_the_braid_group() {
    let representation = swap_representation(2);
    let image = |n, word: &[i64]| Monodromy::of_braid(&representation, &braid(n, word)).unwrap();
    assert_eq!(
        image(3, &[1, 2, 1]).forward(),
        image(3, &[2, 1, 2]).forward()
    );
    // The inverse word gives the inverse map, and a word its maps in application order.
    let word = image(3, &[1, 2]);
    assert_eq!(image(3, &[-2, -1]).forward(), word.backward());
    assert_eq!(word.inverse().forward(), word.backward());
    assert_eq!(word.inverse().backward(), word.forward());
    let steps = image(3, &[2]).after(&image(3, &[1])).unwrap();
    assert_eq!(steps.forward(), word.forward());
    assert_eq!(steps.backward(), word.backward());
    // Winding is a homomorphism from the integers.
    for m in -4i64..=4 {
        let power = word.power(m).unwrap();
        let repeated = [1, 2].repeat(m.unsigned_abs() as usize);
        let expected = image(3, &repeated);
        let expected = if m < 0 {
            expected.backward()
        } else {
            expected.forward()
        };
        assert_eq!(power.forward(), expected);
        for k in -2..=2 {
            let sum = power.after(&word.power(k).unwrap()).unwrap();
            assert_eq!(sum.forward(), word.power(m + k).unwrap().forward());
        }
    }
    // Conjugate braids have one polynomial. The gauge changes the map itself.
    let c = representation.context();
    let polynomial = |m: &Monodromy<Q>| m.forward().characteristic_polynomial(c).unwrap();
    let conjugate = image(3, &[2, 1, -2]);
    assert_ne!(conjugate.forward(), image(3, &[1]).forward());
    assert_eq!(polynomial(&conjugate), polynomial(&image(3, &[1])));
    // A circle with three steps, and a gauge at each of its points.
    let steps = [&[1][..], &[2, 1], &[-2]].map(|w| image(3, w));
    let gauges = [&[2][..], &[1, 2], &[1]].map(|w| image(3, w));
    let around = |steps: &[Monodromy<Q>; 3]| {
        let two = steps[1].after(&steps[0]).unwrap();
        steps[2].after(&two).unwrap()
    };
    let changed = [0, 1, 2].map(|i| {
        let first = steps[i].after(&gauges[i].inverse()).unwrap();
        gauges[(i + 1) % 3].after(&first).unwrap()
    });
    let expected = around(&steps).after(&gauges[0].inverse()).unwrap();
    let expected = gauges[0].after(&expected).unwrap();
    assert_eq!(around(&changed).forward(), expected.forward());
    assert_eq!(polynomial(&around(&changed)), polynomial(&around(&steps)));
}
#[test]
fn maps_that_are_not_invertible_are_rejected() {
    let invalid = Some(Error::InvalidLocalSystem);
    let boundary = Some(Error::BoundaryTypeMismatch);
    let c = context(RationalField, 2);
    let map = |data: &[i128]| LinearMap::new(1, 1, &integers(data), &c).unwrap();
    let one = LinearMap::identity(&1, &c).unwrap();
    let singular = map(&[1, 2, 2, 4]);
    assert_eq!(Monodromy::new(singular, one.clone(), &c).err(), invalid);
    // Invertible, but not orthogonal.
    let shear = map(&[1, 1, 0, 1]);
    assert_eq!(Monodromy::unitary(shear.clone(), &c).err(), invalid);
    let shear = Monodromy::new(shear, map(&[1, -1, 0, 1]), &c).unwrap();
    assert_eq!(shear.is_unitary(), Ok(false));
    assert_eq!(shear.power(5).unwrap().forward(), &map(&[1, 5, 0, 1]));
    assert_eq!(shear.context().dimension(), 2);
    let row = LinearMap::new(1, 0, &integers(&[1, 2]), &c).unwrap();
    assert_eq!(Monodromy::new(row, one.clone(), &c).err(), boundary);
    assert_eq!(
        Monodromy::new(one, LinearMap::identity(&2, &c).unwrap(), &c).err(),
        boundary
    );
    // A map over F_2 is not one over F_3.
    let binary = context(PrimeField::new(2).unwrap(), 2);
    let ternary = context(PrimeField::new(3).unwrap(), 2);
    let swap = LinearMap::swap(&binary).unwrap();
    assert!(Monodromy::new(swap.clone(), swap.clone(), &binary).is_ok());
    assert_eq!(Monodromy::new(swap.clone(), swap, &ternary).err(), boundary);
}
#[test]
fn swap_has_the_expected_euler_factor() {
    let representation = swap_representation(2);
    let c = representation.context();
    let swap = Monodromy::of_braid(&representation, &braid(2, &[1])).unwrap();
    let system = LocalSystem::new(vec![(orbit(2), swap)]).unwrap();
    let factor = &system.factors()[0];
    assert_eq!(factor.orbit().prime(), 2);
    // Eigenvalues 1, 1, 1, -1: (1 - z)^3 (1 + z).
    assert_eq!(factor.polynomial(), integers(&[1, -2, 0, 2, -1]));
    let map = factor.monodromy().forward();
    assert_eq!(map.trace_powers(4, c).unwrap(), integers(&[4, 2, 4, 2, 4]));
    assert_eq!(at(&RationalField, factor.polynomial(), &q(1, 2)), q(3, 16));
    let s = Complex64::ONE;
    near(
        system.euler_product(s).unwrap(),
        complex(16. / 3., 0.),
        1e-14,
    );
    let derivative = system.minus_log_derivative(s).unwrap();
    near(derivative, complex(8. / 3. * 2f64.ln(), 0.), 1e-14);
    let identity = LinearMap::identity(&2, c).unwrap();
    assert_eq!(
        identity.characteristic_polynomial(c).unwrap(),
        integers(&[1, -4, 6, -4, 1])
    );
    assert!(format!("{system:?}").contains("Monodromy"));
}
#[test]
fn trivial_coefficients_give_the_zeta_product() {
    let places = [2, 3, 5].map(|p| (orbit(p), permutation(&[0])));
    let system = LocalSystem::new(places.to_vec()).unwrap();
    // 1 / ((1 - 1/4)(1 - 1/9)(1 - 1/25)) = 25/16.
    let mut exact = Rational::ONE;
    for factor in system.factors() {
        let p = i128::from(factor.orbit().prime());
        let value = at(&RationalField, factor.polynomial(), &q(1, p * p));
        exact = exact.checked_mul(value).unwrap();
    }
    assert_eq!(exact.inverse().unwrap(), q(25, 16));
    near(
        system.euler_product(complex(2., 0.)).unwrap(),
        complex(1.5625, 0.),
        1e-14,
    );
    // At s = it every factor is on the unit circle; here 2^(-s) = -1.
    let single = LocalSystem::new(vec![(orbit(2), permutation(&[0]))]).unwrap();
    let s = complex(0., std::f64::consts::PI / 2f64.ln());
    near(single.euler_product(s).unwrap(), complex(0.5, 0.), 1e-14);
    // A pole at s = 0, and no digits close to it.
    let loss = Err(Error::NumericalPrecisionLoss);
    for near_pole in [0., 1e-9] {
        assert_eq!(system.euler_product(complex(near_pole, 0.)), loss);
        assert_eq!(system.minus_log_derivative(complex(near_pole, 0.)), loss);
    }
    let infinite = Complex64 {
        re: -f64::INFINITY,
        im: 0.,
    };
    assert_eq!(
        system.euler_product(infinite),
        Err(Error::NumericalOverflow)
    );
    // The empty product.
    let empty = LocalSystem::<Q>::new(vec![]).unwrap();
    assert_eq!(empty.euler_product(Complex64::ZERO), Ok(Complex64::ONE));
}
#[test]
fn the_character_modulo_four_gives_catalans_constant() {
    let mut places = vec![];
    for p in (3..4000).step_by(2) {
        if PrimeField::new(p).is_ok() {
            let sign = if p % 4 == 1 { 1 } else { -1 };
            let c = context(RationalField, 1);
            let map = LinearMap::new(1, 1, &integers(&[sign]), &c).unwrap();
            places.push((orbit(p), Monodromy::unitary(map, &c).unwrap()));
        }
    }
    let system = LocalSystem::new(places).unwrap();
    let value = system.euler_product(complex(2., 0.)).unwrap();
    // L(2) = 1 - 1/9 + 1/25 - ...; the omitted primes change its logarithm by less than the
    // sum of 1/(n^2 - 1) for n > 4000.
    near(value, complex(0.915_965_594_177_219, 0.), 2.6e-4);
}
#[test]
fn sheets_over_q_give_the_euler_factors_of_the_field() {
    // The permutation of sheets by Frobenius on the orbit over p has det(1 - z A) equal to
    // the product of 1 - z^f over the places. At unramified primes this is the factor of the
    // Dedekind zeta function.
    let h = |x: f64| x * (6. - x).max(0.);
    for (n, fixing) in [
        (4, vec![]),
        (5, vec![]),
        (7, vec![6]),
        (8, vec![]),
        (15, vec![4]),
    ] {
        let field = AbelianField::new(n, &fixing, 100).unwrap();
        let (mut below, mut above) = (vec![], vec![]);
        for p in [2, 3, 5, 7, 11, 13, 29] {
            let orbits = field.orbits_over(p).unwrap();
            if n % p == 0 {
                continue;
            }
            let mut images = vec![0; field.degree()];
            for place in &orbits {
                let cycle = place.inertia_orbits();
                for (k, sheet) in cycle.iter().enumerate() {
                    images[sheet[0]] = cycle[(k + 1) % cycle.len()][0];
                }
            }
            below.push((orbit(p), permutation(&images)));
            above.extend(orbits.into_iter().map(|place| (place, permutation(&[0]))));
        }
        let below = LocalSystem::new(below).unwrap();
        let above = LocalSystem::new(above).unwrap();
        assert!(above.factors().len() > below.factors().len());
        for s in [complex(1.5, 0.), complex(0.5, 14.1)] {
            let [a, b] = [&below, &above].map(|x| x.euler_product(s).unwrap());
            near(a, b, 1e-10);
            let [a, b] = [&below, &above].map(|x| x.minus_log_derivative(s).unwrap());
            near(a, b, 1e-10);
        }
        let [a, b] = [&below, &above].map(|x| x.periodic_sum(6., h).unwrap());
        near(a, b, 1e-12);
    }
}
#[test]
fn periodic_sums_extend_the_returns() {
    let field = AbelianField::new(4, &[], 4).unwrap();
    let max_time = 50f64.ln();
    let h = |x: f64| (1. - x / max_time).max(0.);
    let returns = field.returns(50, limits()).unwrap();
    let expected: f64 = returns.iter().map(|r| r.weight() * h(r.time())).sum();
    let mut places = vec![];
    for p in (2..=50).filter(|&p| PrimeField::new(p).is_ok()) {
        let orbits = field.orbits_over(p).unwrap();
        places.extend(orbits.into_iter().map(|o| (o, permutation(&[0]))));
    }
    let system = LocalSystem::new(places).unwrap();
    let found = system.periodic_sum(max_time, h).unwrap();
    near(found, complex(expected, 0.), 1e-13);
    // A time equal to a period is included: log 2 with the weight log(2) / sqrt(2).
    let single = LocalSystem::new(vec![(orbit(2), permutation(&[0]))]).unwrap();
    let period = 2f64.ln();
    let only = single
        .periodic_sum(period, |x| f64::from(x <= period))
        .unwrap();
    near(only, complex(period / 2f64.sqrt(), 0.), 1e-15);
    for invalid in [-1., f64::NAN, f64::INFINITY] {
        let result = single.periodic_sum(invalid, h);
        assert_eq!(result, Err(Error::InvalidScale));
    }
    // The number of rounds times the two coefficients does not fit the integer type.
    assert_eq!(
        single.periodic_sum(1e300, h),
        Err(Error::EvaluationLimit(None))
    );
}
#[test]
fn partial_sums_stay_within_their_tail() {
    let representation = swap_representation(2);
    let images = [(2, [1, 2]), (3, [1, -1]), (5, [2, 2]), (7, [2, 1])];
    let places = images.map(|(p, word)| {
        let image = Monodromy::of_braid(&representation, &braid(3, &word)).unwrap();
        (orbit(p), image)
    });
    let system = LocalSystem::new(places.to_vec()).unwrap();
    for s in [complex(1., 0.), complex(0.5, 3.), complex(0.25, -20.)] {
        let exact = system.minus_log_derivative(s).unwrap();
        let mut last = f64::INFINITY;
        for rounds in [0, 1, 4, 16, 64] {
            let partial = system.minus_log_derivative_series(s, rounds).unwrap();
            let tail = partial.tail.unwrap();
            let (re, im) = (partial.value.re - exact.re, partial.value.im - exact.im);
            assert!(re.hypot(im) <= tail + 1e-12, "{rounds} {tail}");
            assert!(tail < last);
            last = tail;
        }
        assert!(last < 0.01);
    }
    // For the trivial system of rank one at a real s the tail is sharp.
    let single = LocalSystem::new(vec![(orbit(2), permutation(&[0]))]).unwrap();
    let partial = single
        .minus_log_derivative_series(Complex64::ONE, 3)
        .unwrap();
    near(partial.value, complex(7. / 8. * 2f64.ln(), 0.), 1e-15);
    assert!((partial.tail.unwrap() - 2f64.ln() / 8.).abs() < 1e-15);
    // No bound for s on the boundary of convergence or a map that is not unitary.
    let tail = |x: &LocalSystem<Q>, s| x.minus_log_derivative_series(s, 2).unwrap().tail;
    assert_eq!(tail(&single, Complex64::ZERO), None);
    let c = context(RationalField, 1);
    let scalar = |n, d| LinearMap::new(1, 1, &[q(n, d)], &c).unwrap();
    let double = Monodromy::new(scalar(2, 1), scalar(1, 2), &c).unwrap();
    let double = LocalSystem::new(vec![(orbit(3), double), (orbit(5), permutation(&[0]))]);
    assert_eq!(tail(&double.unwrap(), Complex64::ONE), None);
}
#[test]
fn places_of_a_local_system_fit_together() {
    let invalid = Some(Error::InvalidLocalSystem);
    let field = AbelianField::new(5, &[], 5).unwrap();
    let one = || permutation(&[0]);
    // Different places over one prime are allowed, and one place twice is not.
    let places = field.orbits_over(11).unwrap();
    let pairs: Vec<_> = places.iter().map(|o| (o.clone(), one())).collect();
    assert_eq!(LocalSystem::new(pairs).unwrap().factors().len(), 4);
    let twice = vec![(orbit(3), one()), (orbit(3), one())];
    assert_eq!(LocalSystem::new(twice).err(), invalid);
    let ranks = vec![(orbit(3), one()), (orbit(5), permutation(&[1, 0]))];
    assert_eq!(LocalSystem::new(ranks).err(), invalid);
    let binary = |p| {
        let c = context(PrimeField::new(p).unwrap(), 1);
        let one = LinearMap::identity(&1, &c).unwrap();
        Monodromy::new(one.clone(), one, &c).unwrap()
    };
    let rings = vec![(orbit(3), binary(2)), (orbit(5), binary(3))];
    assert_eq!(LocalSystem::new(rings).err(), invalid);
}

/// The swap as a gate program, and the Bell operator, both as functors from braids.
fn programs() -> [BraidRepresentation<Program>; 2] {
    let limits = ProgramLimits::default();
    let semantics = ProgramSemantics::default();
    let cnot = |control, target| Gate::Cnot { control, target };
    let gates = vec![cnot(0, 1), cnot(1, 0), cnot(0, 1)];
    let swap = Program::new(2, gates, limits).unwrap();
    let swap = YangBaxterOperator::new(swap.clone(), swap, &limits, |a, b| {
        Ok(semantics.map(a)? == semantics.map(b)?)
    });
    let bell = YangBaxterOperator::bell(limits, &semantics);
    [swap, bell].map(|x| BraidRepresentation::new(x.unwrap(), limits))
}
#[test]
fn closed_diagrams_have_the_traces_of_powers() {
    for representation in programs() {
        for (strands, word) in [(2, &[][..]), (2, &[1]), (2, &[1, 1, 1]), (3, &[1, -2])] {
            let program = representation.map(&braid(strands, word)).unwrap();
            let graph = program.to_graph().unwrap();
            let monodromy = Monodromy::of_diagram(&graph, limits()).unwrap();
            assert_eq!(monodromy.is_unitary(), Ok(true));
            let c = monodromy.context();
            let traces = monodromy.forward().trace_powers(4, c).unwrap();
            assert_eq!(diagram_traces(&graph, 4, limits()).unwrap(), traces);
            // Repeating the word is an independent path to the same diagrams.
            for (m, trace) in traces.iter().enumerate().skip(1) {
                let repeated = representation
                    .map(&braid(strands, &word.repeat(m)))
                    .unwrap();
                let image = Monodromy::of_diagram(&repeated.to_graph().unwrap(), limits());
                assert_eq!(image.unwrap().forward().trace().unwrap(), *trace);
            }
            // Exact simplification keeps every trace.
            let reduced = simplify(&graph, SimplifyOptions::default()).unwrap().graph;
            assert_eq!(
                diagram_traces(reduced.graph(), 4, limits()).unwrap(),
                traces
            );
        }
    }
    // The gates of the swap give the matrix of the swap, hence its polynomial.
    let graph = programs()[0]
        .map(&braid(2, &[1]))
        .unwrap()
        .to_graph()
        .unwrap();
    let swap = Monodromy::of_diagram(&graph, limits()).unwrap();
    let expected = [1, -2, 0, 2, -1].map(C::integer);
    let polynomial = swap.forward().characteristic_polynomial(swap.context());
    assert_eq!(polynomial.unwrap(), expected);
}
#[test]
fn a_global_scalar_changes_the_euler_factor() {
    let wire = |sign: C| {
        let mut graph = Graph::default();
        let site = graph.space().standard_site().unwrap();
        let mut end = || graph.add_node(NodeKind::Boundary, site, None).unwrap();
        let (input, output) = (end(), end());
        graph.add_edge(input, output, EdgeKind::Plain).unwrap();
        graph.set_boundaries(vec![input], vec![output]).unwrap();
        graph.multiply_scalar(sign).unwrap();
        graph
    };
    let (plus, minus) = (wire(C::ONE), wire(C::integer(-1)));
    let integers = |x: [i128; 3]| x.map(C::integer).to_vec();
    assert_eq!(
        diagram_traces(&plus, 2, limits()).unwrap(),
        integers([2, 2, 2])
    );
    assert_eq!(
        diagram_traces(&minus, 2, limits()).unwrap(),
        integers([2, -2, 2])
    );
    let polynomial = |graph: &Graph| {
        let m = Monodromy::of_diagram(graph, limits()).unwrap();
        m.forward().characteristic_polynomial(m.context()).unwrap()
    };
    assert_eq!(polynomial(&plus), integers([1, -2, 1]));
    assert_eq!(polynomial(&minus), integers([1, 2, 1]));
    // Twice a unitary map is rejected.
    let double = Monodromy::of_diagram(&wire(C::integer(2)), limits());
    assert_eq!(double.err(), Some(Error::InvalidLocalSystem));
    // The phase i has the factor 1 / (1 - i 2^(-s))^2.
    let system = Monodromy::of_diagram(&wire(C::omega(2)), limits()).unwrap();
    let system = LocalSystem::new(vec![(orbit(2), system)]).unwrap();
    let value = system.euler_product(Complex64::ONE).unwrap();
    // (1 - i/2)^-2 = (3/4 + i) / (25/16).
    near(value, complex(0.48, 0.64), 1e-14);
}
#[test]
fn diagrams_without_a_trace_are_rejected() {
    let mut graph = Graph::default();
    let site = graph.space().standard_site().unwrap();
    let output = graph.add_node(NodeKind::Boundary, site, None).unwrap();
    let phase = Some(RationalPhase::ZERO);
    let state = graph.add_node(NodeKind::ZSpider, site, phase).unwrap();
    graph.add_edge(state, output, EdgeKind::Plain).unwrap();
    graph.set_boundaries(vec![], vec![output]).unwrap();
    let boundary = Some(Error::BoundaryTypeMismatch);
    assert_eq!(diagram_traces(&graph, 1, limits()).err(), boundary);
    assert_eq!(Monodromy::of_diagram(&graph, limits()).err(), boundary);
    // A transport from one site to another is not a loop.
    let mut space = EuclideanSpace::new(1);
    let sites = [0., 1.].map(|x| space.add_site(Point::new(vec![x]).unwrap()).unwrap());
    let mut graph = Graph::new(space);
    let ends = sites.map(|s| graph.add_node(NodeKind::Boundary, s, None).unwrap());
    graph
        .add_edge(ends[0], ends[1], EdgeKind::Transport)
        .unwrap();
    graph.set_boundaries(vec![ends[0]], vec![ends[1]]).unwrap();
    assert_eq!(graph.clone().trace().err(), Some(Error::NonLocalEdge));
    // Its map is the identity, which does not record the sites.
    assert!(Monodromy::of_diagram(&graph, limits()).is_ok());
}
#[test]
fn tensor_products_multiply_traces() {
    let c = context(RationalField, 2);
    let map = |data: &[i128]| LinearMap::new(1, 1, &integers(data), &c).unwrap();
    let (a, b) = (map(&[1, 2, 0, 3]), map(&[0, 1, 1, 1]));
    let traces = |m: &LinearMap<Q>| m.trace_powers(6, &c).unwrap();
    let both = traces(&a.beside(&b, &c).unwrap());
    for ((x, y), z) in traces(&a).iter().zip(traces(&b)).zip(both) {
        assert_eq!(x.checked_mul(y).unwrap(), z);
    }
}
