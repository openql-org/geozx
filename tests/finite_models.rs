// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! Local errors, action groupoids, forms, cochain complexes, and circle spectra.
use geozx::{
    Cyclotomic8 as C, Error, EuclideanSpace, EvaluationLimits, RationalPhase,
    algebra::{
        rational::{Rational, RationalField},
        rational_matrix::RationalMatrix,
        ring::{CyclotomicRing, PrimeField, Ring},
    },
    arithmetic_curve::*,
    category::{Functor, ProgramSemantics},
    numeric::Complex64,
    program::ProgramLimits,
    representation::{BraidRepresentation, LinearContext, LinearMap, YangBaxterOperator},
    tensor_network::{Leg, Tensor, TensorNetwork},
    topology::{Braid, TopologyLimits},
};
use std::f64::consts::PI;
#[path = "common/random.rs"]
mod random;
use random::Random;

type Q = RationalField;
fn limits() -> EvaluationLimits {
    EvaluationLimits::default()
}
fn work(max_work: usize) -> EvaluationLimits {
    EvaluationLimits {
        max_work,
        ..limits()
    }
}
fn entries(max_entries: usize) -> EvaluationLimits {
    EvaluationLimits {
        max_entries,
        ..limits()
    }
}
fn q(n: i128, d: i128) -> Rational {
    Rational::new(n, d).unwrap()
}
fn integers(values: &[i128]) -> Vec<Rational> {
    values.iter().map(|&n| q(n, 1)).collect()
}
fn matrix(rows: usize, columns: usize, data: &[i128]) -> RationalMatrix {
    RationalMatrix::integers(rows, columns, data).unwrap()
}
fn diagonal(a: Rational, b: Rational) -> Tensor<Rational> {
    Tensor::new(vec![2, 2], vec![a, Rational::ZERO, Rational::ZERO, b]).unwrap()
}
fn near(a: f64, b: f64) {
    assert!((a - b).abs() < 1e-12 * (1. + a.abs()), "{a} {b}");
}
/// Coefficients of det(1 - z A).
fn polynomial(a: &RationalMatrix) -> Vec<Rational> {
    let c = LinearContext::new(RationalField, a.rows(), limits()).unwrap();
    let map = LinearMap::new(1, 1, a.data(), &c).unwrap();
    map.characteristic_polynomial(&c).unwrap()
}

#[test]
fn local_errors_have_the_worked_values() {
    let t = diagonal(q(1, 1), q(2, 3));
    let u = diagonal(q(1, 1), q(0, 1));
    let error = |norm| relative_error(&t, &u, norm, limits()).unwrap();
    let cases = [
        (LocalNorm::Prime(2), (q(1, 2), 1), 1.),
        (LocalNorm::Prime(3), (q(1, 1), 1), 0.),
        (LocalNorm::RealSup, (q(2, 3), 1), 1.5f64.log2()),
        (
            LocalNorm::RealEuclidean,
            (q(4, 13), 2),
            13f64.log2() / 2. - 1.,
        ),
    ];
    for (norm, power, bits) in cases {
        assert_eq!(error(norm).power(), power);
        near(error(norm).bits().unwrap(), bits);
        // The sign does not matter.
        let negative = |x: &Rational| Ok(x.negated());
        let swapped = [&t, &u].map(|x| x.map(negative).unwrap());
        let found = relative_error(&swapped[0], &swapped[1], norm, limits());
        assert_eq!(found.unwrap(), error(norm));
        let exact = relative_error(&t, &t, norm, limits()).unwrap();
        assert_eq!((exact.bits(), exact.bits_per_copy(3)), (None, Ok(None)));
        assert_eq!(exact.is_within(q(1000, 1)), Ok(true));
    }
    // An error of twice the size has precision -1.
    let triple = diagonal(q(3, 1), q(2, 1));
    let double = relative_error(&t, &triple, LocalNorm::RealSup, limits()).unwrap();
    assert_eq!((double.power().0, double.bits()), (q(2, 1), Some(-1.)));
    assert_eq!(double.bits_per_copy(0), Err(Error::InvalidScale));
    // 3^(-2) on two copies is log2(3) for each.
    let nine = relative_error(
        &diagonal(q(1, 1), q(9, 1)),
        &u,
        LocalNorm::Prime(3),
        limits(),
    );
    near(
        nine.unwrap().bits_per_copy(2).unwrap().unwrap(),
        3f64.log2(),
    );
}
#[test]
fn thresholds_are_decided_exactly() {
    let one = Tensor::new(vec![1], vec![q(1, 1)]).unwrap();
    let error = |x: Rational| {
        let approximation = Tensor::new(vec![1], vec![q(1, 1).checked_add(x).unwrap()]);
        relative_error(&one, &approximation.unwrap(), LocalNorm::RealSup, limits()).unwrap()
    };
    // At powers of two the threshold is attained.
    for (x, bits) in [(q(1, 8), 3), (q(1, 1), 0), (q(4, 1), -2)] {
        assert_eq!(error(x).is_within(q(bits, 1)), Ok(true));
        assert_eq!(error(x).is_within(q(10 * bits + 1, 10)), Ok(false));
        assert_eq!(error(x).is_within(q(10 * bits - 1, 10)), Ok(true));
    }
    for n in 1..30 {
        for (k, m) in [(-5, 2), (-1, 3), (1, 2), (2, 3), (3, 2), (4, 1)] {
            let expected = (n as f64 / 7.).log2() <= -(k as f64) / m as f64;
            assert_eq!(
                error(q(n, 7)).is_within(q(k, m)),
                Ok(expected),
                "{n} {k} {m}"
            );
        }
    }
    // For the Frobenius norm the square is compared: sqrt(2)/2 = 2^(-1/2).
    let t = diagonal(q(1, 1), q(1, 1));
    let u = diagonal(q(1, 1), q(0, 1));
    let root = relative_error(&t, &u, LocalNorm::RealEuclidean, limits()).unwrap();
    assert_eq!(root.power(), (q(1, 2), 2));
    assert_eq!(root.is_within(q(1, 2)), Ok(true));
    assert_eq!(root.is_within(q(51, 100)), Ok(false));
    // Powers of two outside the range decide the comparison.
    assert_eq!(error(q(1, 7)).is_within(q(1000, 1)), Ok(false));
    assert_eq!(error(q(7, 1)).is_within(q(-1000, 1)), Ok(true));
    let overflow = Err(Error::ArithmeticOverflow);
    assert_eq!(error(q(1, 8)).is_within(q(2999, 1000)), overflow);
    assert_eq!(root.is_within(q(i128::MAX, 1)), overflow);
    assert_eq!(root.is_within(q(1, i128::MAX)), overflow);
}
#[test]
fn local_error_inputs_are_checked() {
    let t = diagonal(q(1, 1), q(2, 3));
    let error = |t, u, norm, limits| relative_error(t, u, norm, limits).err();
    let flat = Tensor::new(vec![4], t.data().to_vec()).unwrap();
    let sup = LocalNorm::RealSup;
    assert_eq!(error(&t, &flat, sup, limits()), Some(Error::ShapeMismatch));
    assert_eq!(
        error(&t, &t, sup, entries(3)),
        Some(Error::EvaluationLimit(Some("max_entries")))
    );
    let zero = diagonal(Rational::ZERO, Rational::ZERO);
    let unsupported = Some(Error::UnsupportedCoefficient);
    assert_eq!(error(&zero, &t, sup, limits()), unsupported);
    let composite = LocalNorm::Prime(6);
    assert_eq!(
        error(&t, &t, composite, limits()),
        Some(Error::InvalidModulus)
    );
    assert_eq!(prime_absolute_value(q(18, 5), 3), Ok(q(1, 9)));
    assert_eq!(prime_absolute_value(q(18, 5), 5), Ok(q(5, 1)));
    assert_eq!(prime_absolute_value(Rational::ZERO, 5), Ok(Rational::ZERO));
}
#[test]
fn residues_solve_their_congruences() {
    assert_eq!(residue(q(1, 3), 2, 3), Ok(3));
    assert_eq!(residue(q(1, 2), 2, 1), Err(Error::UnsupportedCoefficient));
    assert_eq!(residue(q(1, 3), 2, 0), Err(Error::InvalidScale));
    assert_eq!(residue(q(1, 3), 4, 1), Err(Error::InvalidModulus));
    assert_eq!(residue(q(1, 3), 2, 63), Err(Error::ArithmeticOverflow));
    assert_eq!(residue(q(1, 3), 2, 200), Err(Error::ArithmeticOverflow));
    assert_eq!(residue(q(-1, 1), 2, 62), Ok((1 << 62) - 1));
    for (p, digits, modulus) in [(2, 5, 32), (3, 3, 27), (7, 2, 49)] {
        for n in -20i128..=20 {
            for d in (1i128..=20).filter(|d| d % i128::from(p) != 0) {
                let r = residue(q(n, d), p, digits).unwrap();
                assert!((0..modulus).contains(&r) && (r * d - n) % modulus == 0);
                // A residue approximates x to p^(-digits).
                let error = q(n, d).checked_add(q(-r, 1)).unwrap();
                let size = prime_absolute_value(error, p).unwrap();
                assert!(size.numerator() * modulus <= size.denominator());
            }
        }
    }
}
#[test]
fn copies_do_not_keep_a_fixed_error() {
    // For T = diag(1, 2/3) and U = diag(1, 0) the error of U^k stays 1/2 at the prime two, so
    // the precision for each copy tends to zero. One witness says nothing about large k.
    let (t, u) = ([q(1, 1), q(2, 3)], [q(1, 1), q(0, 1)]);
    let power = |x: &[Rational; 2], k: u32| {
        let mut data = vec![Rational::ONE];
        for _ in 0..k {
            let next = data
                .iter()
                .flat_map(|a| x.map(|b| a.checked_mul(b).unwrap()));
            data = next.collect();
        }
        Tensor::new(vec![data.len()], data).unwrap()
    };
    for k in 1..=6 {
        let (t, u) = (power(&t, k), power(&u, k));
        let error = relative_error(&t, &u, LocalNorm::Prime(2), limits()).unwrap();
        assert_eq!(error.power().0, q(1, 2));
        near(error.bits_per_copy(k).unwrap().unwrap(), 1. / f64::from(k));
    }
}

/// The symmetric group on three letters, acting on them.
fn symmetric() -> FiniteAction {
    let elements = [
        [0, 1, 2],
        [1, 2, 0],
        [2, 0, 1],
        [1, 0, 2],
        [0, 2, 1],
        [2, 1, 0],
    ];
    let product = |g: [usize; 3], h: [usize; 3]| h.map(|x| g[x]);
    let position = |g| elements.iter().position(|&e| e == g).unwrap();
    let table = elements
        .iter()
        .flat_map(|&g| elements.map(|h| position(product(g, h))));
    let group = FiniteGroup::new(6, table.collect(), limits()).unwrap();
    FiniteAction::new(group, 3, elements.concat(), limits()).unwrap()
}
/// The group of order two exchanging two of three points.
fn reflection() -> FiniteAction {
    let group = FiniteGroup::cyclic(2, limits()).unwrap();
    FiniteAction::new(group, 3, vec![0, 1, 2, 1, 0, 2], limits()).unwrap()
}
fn check_groupoid(action: &FiniteAction) {
    let (n, points) = (action.group().order(), action.points());
    assert_eq!(action.arrow_count(), n * points);
    let arrows = (0..n).flat_map(|g| (0..points).map(move |x| (g, x)));
    let arrows: Vec<_> = arrows.map(|(g, x)| action.arrow(g, x).unwrap()).collect();
    let one = |x| action.arrow(action.group().identity(), x).unwrap();
    let boundary = Err(Error::BoundaryTypeMismatch);
    for &a in &arrows {
        assert_eq!(action.compose(a, one(a.source())), Ok(a));
        assert_eq!(action.compose(one(a.target()), a), Ok(a));
        let back = action.inverse(a).unwrap();
        assert_eq!(action.compose(back, a), Ok(one(a.source())));
        assert_eq!(action.compose(a, back), Ok(one(a.target())));
        for &b in &arrows {
            let whole = action.compose(b, a);
            if b.source() != a.target() {
                assert_eq!(whole, boundary);
                continue;
            }
            let whole = whole.unwrap();
            assert_eq!((whole.source(), whole.target()), (a.source(), b.target()));
            assert_eq!(
                whole.element(),
                action.group().multiply(b.element(), a.element()).unwrap()
            );
        }
    }
    // Orbits and stabilizers, Burnside's count of orbits, and |X| / |G|.
    let orbits = action.orbits();
    let mut covered = orbits.concat();
    covered.sort_unstable();
    assert_eq!(covered, (0..points).collect::<Vec<_>>());
    for orbit in &orbits {
        for &x in orbit {
            assert_eq!(action.stabilizer(x).unwrap().len() * orbit.len(), n);
        }
    }
    let fixed = arrows.iter().filter(|a| a.source() == a.target()).count();
    assert_eq!(fixed, n * orbits.len());
    assert_eq!(action.cardinality(), Ok(q(points as i128, n as i128)));
}
#[test]
fn action_groupoids_count_orbits_and_stabilizers() {
    let action = reflection();
    assert_eq!(action.orbits(), [vec![0, 1], vec![2]]);
    assert_eq!(action.arrow_count(), 6);
    let sizes = [0, 1, 2].map(|x| action.stabilizer(x).unwrap().len());
    assert_eq!(sizes, [1, 1, 2]);
    assert_eq!(action.cardinality(), Ok(q(3, 2)));
    let other = symmetric();
    assert_eq!(other.orbits().len(), 1);
    check_groupoid(&action);
    check_groupoid(&other);
    // Independent factors multiply orbits; one group on both factors can give more of them.
    let pairs = other.product(&other, limits()).unwrap();
    assert_eq!((pairs.group().order(), pairs.orbits().len()), (36, 1));
    let diagonal = other.diagonal(&other, limits()).unwrap();
    assert_eq!(diagonal.orbits(), [vec![0, 4, 8], vec![1, 2, 3, 5, 6, 7]]);
    let mixed = other.product(&action, limits()).unwrap();
    assert_eq!(mixed.orbits().len(), 2);
    for action in [&pairs, &diagonal, &mixed] {
        check_groupoid(action);
    }
}
#[test]
fn shifts_of_a_discrete_orbit_form_a_cyclic_flow() {
    let group = FiniteGroup::cyclic(8, limits()).unwrap();
    assert_eq!(group.multiply(3, 5), Ok(0));
    assert_eq!(group.inverse(3), Ok(5));
    let images = (0..64).map(|k| (k / 8 + k % 8) % 8);
    let flow = FiniteAction::new(group, 8, images.collect(), limits()).unwrap();
    let (first, second) = (flow.arrow(3, 6).unwrap(), flow.arrow(5, 1).unwrap());
    let whole = flow.compose(second, first).unwrap();
    assert_eq!((whole.element(), whole.target()), (0, 6));
}
#[test]
fn broken_groups_and_actions_are_rejected() {
    let invalid = Some(Error::InvalidGroupAction);
    let group = |order, table: &[usize]| FiniteGroup::new(order, table.to_vec(), limits()).err();
    assert_eq!(group(0, &[]), invalid);
    assert_eq!(group(2, &[0, 1, 1]), invalid);
    assert_eq!(group(2, &[0, 1, 1, 2]), invalid);
    // No neutral element, and a monoid without inverses.
    assert_eq!(group(2, &[0, 0, 1, 1]), invalid);
    assert_eq!(group(2, &[0, 0, 0, 1]), invalid);
    // Every row and column is a permutation and every square is neutral, but no group of
    // order five has an element of order two.
    let quasigroup = [
        0, 1, 2, 3, 4, 1, 0, 3, 4, 2, 2, 4, 0, 1, 3, 3, 2, 4, 0, 1, 4, 3, 1, 2, 0,
    ];
    assert_eq!(group(5, &quasigroup), invalid);
    let two = || FiniteGroup::cyclic(2, limits()).unwrap();
    let action = |points, images: &[usize]| {
        FiniteAction::new(two(), points, images.to_vec(), limits()).err()
    };
    assert_eq!(action(2, &[0, 1, 1]), invalid);
    assert_eq!(action(2, &[0, 1, 1, 2]), invalid);
    assert_eq!(action(2, &[1, 0, 1, 0]), invalid);
    // A cycle of three points does not have order two.
    assert_eq!(action(3, &[0, 1, 2, 1, 2, 0]), invalid);
    let good = reflection();
    assert_eq!(two().multiply(0, 2), Err(Error::InvalidGroupAction));
    assert_eq!(two().inverse(2), Err(Error::InvalidGroupAction));
    assert_eq!(good.arrow(2, 0).err(), invalid);
    assert_eq!(good.arrow(0, 3).err(), invalid);
    assert_eq!(good.stabilizer(3).err(), invalid);
    assert_eq!(good.diagonal(&symmetric(), limits()).err(), invalid);

    let limit = Some(Error::EvaluationLimit(Some("max_work")));
    assert!(FiniteGroup::cyclic(3, work(27)).is_ok());
    assert_eq!(FiniteGroup::cyclic(3, work(26)).err(), limit);
    let images = vec![0, 1, 2, 1, 0, 2];
    assert!(FiniteAction::new(two(), 3, images.clone(), work(12)).is_ok());
    assert_eq!(FiniteAction::new(two(), 3, images, work(11)).err(), limit);
    assert_eq!(
        FiniteAction::new(two(), usize::MAX, vec![], limits()).err(),
        Some(Error::EvaluationLimit(None))
    );
    assert_eq!(good.product(&good, work(63)).err(), limit);
    assert_eq!(good.diagonal(&good, work(17)).err(), limit);
}
/// The sum over closed walks of m arrows, by enumeration.
fn closed_walks(action: &FiniteAction, weights: &[Rational], m: usize) -> Rational {
    fn extend(
        action: &FiniteAction,
        weights: &[Rational],
        m: usize,
        [start, at]: [usize; 2],
    ) -> Rational {
        if m == 0 {
            return if start == at {
                Rational::ONE
            } else {
                Rational::ZERO
            };
        }
        let mut total = Rational::ZERO;
        for (g, weight) in weights.iter().enumerate() {
            let next = action.arrow(g, at).unwrap().target();
            let rest = extend(action, weights, m - 1, [start, next]);
            total = total
                .checked_add(weight.checked_mul(rest).unwrap())
                .unwrap();
        }
        total
    }
    let starts = (0..action.points()).map(|x| extend(action, weights, m, [x, x]));
    starts.fold(Rational::ZERO, |sum, x| sum.checked_add(x).unwrap())
}
#[test]
fn transfer_traces_count_closed_walks() {
    let weights = [q(1, 1), q(1, 2), q(0, 1), q(-2, 3), q(3, 1), q(1, 5)];
    for (action, weights) in [(symmetric(), &weights[..]), (reflection(), &weights[3..5])] {
        let (map, c) = action.transfer(RationalField, weights, limits()).unwrap();
        let traces = map.trace_powers(5, &c).unwrap();
        for (m, trace) in traces.iter().enumerate() {
            assert_eq!(*trace, closed_walks(&action, weights, m));
        }
        // A ring of m copies of the matrix, contracted as a tensor network.
        for m in 2..=4 {
            let space = EuclideanSpace::new(0);
            let site = space.standard_site().unwrap();
            let mut network = TensorNetwork::new(RationalField, space);
            let add = |network: &mut TensorNetwork<Q>| {
                network.add_tensor(site, map.tensor().clone()).unwrap()
            };
            let ids: Vec<_> = (0..m).map(|_| add(&mut network)).collect();
            for k in 0..m {
                let leg = |tensor, axis| Leg { tensor, axis };
                network
                    .bond(leg(ids[k], 1), leg(ids[(k + 1) % m], 0))
                    .unwrap();
            }
            let value = network.contract(limits()).unwrap();
            assert_eq!(value.data(), [traces[m]]);
        }
    }
    let action = reflection();
    let short = action.transfer(RationalField, &weights[..1], limits());
    assert_eq!(short.err(), Some(Error::ShapeMismatch));
}
#[test]
fn frobenius_in_the_galois_action_gives_the_places() {
    for (n, fixing) in [
        (5, vec![]),
        (8, vec![]),
        (7, vec![6]),
        (15, vec![4]),
        (1, vec![]),
    ] {
        let field = AbelianField::new(n, &fixing, 100).unwrap();
        let action = field.galois_action(limits()).unwrap();
        check_groupoid(&action);
        assert_eq!(action.orbits().len(), 1);
        for p in [2, 3, 5, 7, 11, 13] {
            if n % p == 0 {
                continue;
            }
            let frobenius = field
                .sheets()
                .iter()
                .position(|s| s.contains(&(p % n)))
                .unwrap();
            let mut weights = vec![Rational::ZERO; field.degree()];
            weights[frobenius] = Rational::ONE;
            let (map, c) = action.transfer(RationalField, &weights, limits()).unwrap();
            // The product of 1 - z^f over the places.
            let mut expected = vec![Rational::ONE];
            for place in field.orbits_over(p).unwrap() {
                let f = place.residue_degree() as usize;
                let mut next = expected.clone();
                next.resize(expected.len() + f, Rational::ZERO);
                for (k, x) in expected.iter().enumerate() {
                    next[k + f] = next[k + f].checked_add(x.negated()).unwrap();
                }
                expected = next;
            }
            assert_eq!(map.characteristic_polynomial(&c).unwrap(), expected);
        }
    }
    let field = AbelianField::new(5, &[], 5).unwrap();
    assert_eq!(
        field.galois_action(work(63)).err(),
        Some(Error::EvaluationLimit(Some("max_work")))
    );
}

#[test]
fn rational_matrices_solve_their_systems() {
    let a = matrix(2, 3, &[1, 2, 3, 2, 4, 7]);
    assert_eq!((a.rows(), a.columns(), a.rank(limits())), (2, 3, Ok(2)));
    assert_eq!(a.kernel(limits()).unwrap(), [integers(&[-2, 1, 0])]);
    assert_eq!(a.transpose(), matrix(3, 2, &[1, 2, 2, 4, 3, 7]));
    let square = a.multiply(&a.transpose(), limits()).unwrap();
    assert_eq!(square, matrix(2, 2, &[14, 31, 31, 69]));
    assert_eq!(a.apply(&integers(&[1, 1, 1])).unwrap(), integers(&[6, 13]));
    let inverse = square.inverse(limits()).unwrap();
    let one = RationalMatrix::identity(2, limits()).unwrap();
    assert_eq!(square.multiply(&inverse, limits()).unwrap(), one);
    assert_eq!(one.add(&one).unwrap(), matrix(2, 2, &[2, 0, 0, 2]));
    // A zero in the first pivot position needs a row exchange.
    let exchange = matrix(2, 2, &[0, 1, 1, 0]);
    assert_eq!(exchange.inverse(limits()).unwrap(), exchange);
    // No equations leave everything free; no unknowns leave nothing.
    let empty = matrix(0, 3, &[]);
    assert_eq!(empty.kernel(limits()).unwrap().len(), 3);
    assert_eq!(empty.transpose().rank(limits()), Ok(0));
    let zero = empty.transpose().multiply(&empty, limits()).unwrap();
    assert_eq!(zero, matrix(3, 3, &[0; 9]));
    let shape = Some(Error::ShapeMismatch);
    assert_eq!(RationalMatrix::new(2, 2, vec![]).err(), shape);
    assert_eq!(a.multiply(&a, limits()).err(), shape);
    assert_eq!(a.add(&one).err(), shape);
    assert_eq!(a.apply(&[]).err(), shape);
    assert_eq!(a.inverse(limits()).err(), shape);
    let singular = matrix(2, 2, &[1, 2, 2, 4]);
    assert_eq!(singular.inverse(limits()), Err(Error::InvalidUnit));
    let limit = Err(Error::EvaluationLimit(Some("max_work")));
    assert_eq!(a.rank(work(12)), Ok(2));
    assert_eq!(a.rank(work(11)), limit);
    assert_eq!(
        a.rank(entries(5)),
        Err(Error::EvaluationLimit(Some("max_entries")))
    );
    assert!(one.multiply(&one, work(8)).is_ok());
    assert_eq!(
        one.multiply(&one, work(7)).err(),
        Some(Error::EvaluationLimit(Some("max_work")))
    );
    assert_eq!(
        matrix(0, 3, &[]).rank(entries(2)),
        Err(Error::EvaluationLimit(Some("max_entries")))
    );
}
/// All principal minors are nonnegative.
fn is_semidefinite(a: &[i128], n: usize) -> bool {
    (1..1usize << n).all(|subset| {
        let s: Vec<_> = (0..n).filter(|k| subset >> k & 1 == 1).collect();
        let m = |i: usize, j: usize| a[s[i] * n + s[j]];
        let determinant = match s.len() {
            1 => m(0, 0),
            2 => m(0, 0) * m(1, 1) - m(0, 1) * m(1, 0),
            _ => (0..3).fold(0, |sum, k| {
                let (i, j) = ((k + 1) % 3, (k + 2) % 3);
                sum + m(0, k) * (m(1, i) * m(2, j) - m(1, j) * m(2, i))
            }),
        };
        determinant >= 0
    })
}
#[test]
fn semidefinite_forms_are_certified() {
    let form = GramForm::new(matrix(2, 2, &[1, 1, 1, 1]), limits()).unwrap();
    assert_eq!(form.quotient_basis(), [0]);
    assert_eq!(form.quotient_metric(), &matrix(1, 1, &[1]));
    assert_eq!(form.projection(), &matrix(1, 2, &[1, 1]));
    assert_eq!(form.null_space(limits()).unwrap(), [integers(&[-1, 1])]);
    let value = |x: &[i128]| form.pairing(&integers(x), &integers(x)).unwrap();
    assert_eq!((value(&[1, 0]), value(&[1, 1])), (q(1, 1), q(4, 1)));
    let invalid = Some(Error::InvalidMetric);
    for bad in [[1, 2, 2, 1], [1, 2, 1, 1], [0, 1, 1, 5], [-1, 0, 0, 1]] {
        assert_eq!(GramForm::new(matrix(2, 2, &bad), limits()).err(), invalid);
    }
    assert_eq!(
        GramForm::new(matrix(1, 2, &[1, 1]), limits()).err(),
        invalid
    );
    let shape = Err(Error::ShapeMismatch);
    assert_eq!(form.pairing(&integers(&[1]), &integers(&[1, 2])), shape);
    assert_eq!(form.pairing(&integers(&[1, 2]), &integers(&[1])), shape);
    assert_eq!(
        GramForm::standard(3, work(26)).err(),
        Some(Error::EvaluationLimit(Some("max_work")))
    );
    // All symmetric matrices of size three with entries from -1 to 2, by principal minors.
    let mut counts = [0; 2];
    for code in 0..4usize.pow(6) {
        let e: Vec<_> = (0..6).map(|k| (code >> (2 * k) & 3) as i128 - 1).collect();
        let a = [e[0], e[1], e[2], e[1], e[3], e[4], e[2], e[4], e[5]];
        let form = GramForm::new(matrix(3, 3, &a), limits());
        let expected = is_semidefinite(&a, 3);
        counts[usize::from(expected)] += 1;
        assert_eq!(form.is_ok(), expected, "{a:?}");
        let Ok(form) = form else { continue };
        let null = form.null_space(limits()).unwrap();
        assert_eq!(null.len() + form.quotient_basis().len(), 3);
        for x in &null {
            assert_eq!(form.matrix().apply(x).unwrap(), integers(&[0; 3]));
        }
        // The form is the metric of the quotient after projection.
        let p = form.projection();
        let image = form.quotient_metric().multiply(p, limits()).unwrap();
        let back = p.transpose().multiply(&image, limits()).unwrap();
        assert_eq!(&back, form.matrix());
    }
    assert!(counts[0] > 100 && counts[1] > 100, "{counts:?}");
}
fn standard(sizes: &[usize]) -> Vec<GramForm> {
    let forms = sizes.iter().map(|&n| GramForm::standard(n, limits()));
    forms.collect::<Result<_, _>>().unwrap()
}
#[test]
fn the_triangle_has_a_harmonic_cycle_until_it_is_filled() {
    let edges = matrix(3, 3, &[-1, 1, 0, 0, -1, 1, 1, 0, -1]);
    let open = CochainComplex::new(
        vec![edges.clone(), matrix(0, 3, &[])],
        standard(&[3, 3, 0]),
        limits(),
    )
    .unwrap();
    assert_eq!(open.betti_numbers(), [1, 1, 0]);
    // Eigenvalues 0, 3, 3: det(1 - z L) = (1 - 3 z)^2.
    let laplacian = open.laplacian(1, limits()).unwrap();
    assert_eq!(polynomial(&laplacian), integers(&[1, -6, 9, 0]));
    assert_eq!(open.harmonic(1, limits()).unwrap(), [integers(&[1, 1, 1])]);
    assert_eq!(open.harmonic(0, limits()).unwrap(), [integers(&[1, 1, 1])]);
    let filled = CochainComplex::new(
        vec![edges.clone(), matrix(1, 3, &[1, 1, 1])],
        standard(&[3, 3, 1]),
        limits(),
    )
    .unwrap();
    assert_eq!(filled.betti_numbers(), [1, 0, 0]);
    let three = matrix(3, 3, &[3, 0, 0, 0, 3, 0, 0, 0, 3]);
    assert_eq!(filled.laplacian(1, limits()).unwrap(), three);
    assert!(filled.harmonic(1, limits()).unwrap().is_empty());

    let invalid = Some(Error::InvalidCochainComplex);
    let new = |d: Vec<RationalMatrix>, m| CochainComplex::new(d, m, limits()).err();
    let bad = vec![edges.clone(), matrix(1, 3, &[1, 1, 0])];
    assert_eq!(new(bad, standard(&[3, 3, 1])), invalid);
    assert_eq!(new(vec![edges.clone()], standard(&[3, 2])), invalid);
    assert_eq!(new(vec![edges.clone()], standard(&[3])), invalid);
    assert_eq!(new(vec![], vec![]), invalid);
    let degenerate = GramForm::new(matrix(3, 3, &[0; 9]), limits()).unwrap();
    let metrics = vec![standard(&[3]).remove(0), degenerate];
    assert_eq!(new(vec![edges], metrics), Some(Error::InvalidMetric));
    assert_eq!(filled.adjoint(2, limits()).err(), invalid);
    assert_eq!(filled.laplacian(3, limits()).err(), invalid);
}
#[test]
fn harmonic_vectors_represent_cohomology_for_every_metric() {
    let mut random = Random(0x1234_5678_9abc_def0);
    let mut nonzero = 0;
    for _ in 0..40 {
        let n: [usize; 3] = [0; 3].map(|_| 1 + random.below(4));
        let mut small = |count: usize| -> Vec<i128> {
            (0..count).map(|_| random.below(3) as i128 - 1).collect()
        };
        let d0 = matrix(n[1], n[0], &small(n[0] * n[1]));
        // Rows of d1 are combinations of the vectors that annihilate the image of d0.
        let annihilators = d0.transpose().kernel(limits()).unwrap();
        let weights = matrix(n[2], annihilators.len(), &small(n[2] * annihilators.len()));
        let rows = RationalMatrix::new(annihilators.len(), n[1], annihilators.concat()).unwrap();
        let d1 = weights.multiply(&rows, limits()).unwrap();
        // 1 + B^T B is positive definite.
        let metrics = n.map(|size| {
            let b = matrix(size, size, &small(size * size));
            let square = b.transpose().multiply(&b, limits()).unwrap();
            let one = RationalMatrix::identity(size, limits()).unwrap();
            GramForm::new(square.add(&one).unwrap(), limits()).unwrap()
        });
        let d = [d0, d1];
        let complex = CochainComplex::new(d.to_vec(), metrics.to_vec(), limits()).unwrap();
        let betti = complex.betti_numbers();
        assert_eq!(betti[0] + betti[2] + n[1], n[0] + n[2] + betti[1]);
        for j in 0..3 {
            let laplacian = complex.laplacian(j, limits()).unwrap();
            // Self-adjoint for the metric, and nonnegative.
            let form = metrics[j].matrix().multiply(&laplacian, limits()).unwrap();
            assert!(GramForm::new(form, limits()).is_ok());
            let harmonic = complex.harmonic(j, limits()).unwrap();
            assert_eq!(harmonic.len(), betti[j]);
            for x in &harmonic {
                nonzero += 1;
                let zero = |v: Vec<Rational>| v.iter().all(|&y| y == Rational::ZERO);
                assert!(j == 2 || zero(d[j].apply(x).unwrap()));
                let adjoint = |j| complex.adjoint(j, limits()).unwrap();
                assert!(j == 0 || zero(adjoint(j - 1).apply(x).unwrap()));
            }
        }
    }
    assert!(nonzero > 40);
}

fn phase(n: i128, d: i128) -> RationalPhase {
    RationalPhase::new(n, d).unwrap()
}
fn bell(word: &[i64], strands: usize) -> Monodromy<CyclotomicRing> {
    let programs = ProgramLimits::default();
    let operator = YangBaxterOperator::bell(programs, &ProgramSemantics::default()).unwrap();
    let braid = Braid::new(strands, word, &TopologyLimits::default()).unwrap();
    let program = BraidRepresentation::new(operator, programs)
        .map(&braid)
        .unwrap();
    Monodromy::of_diagram(&program.to_graph().unwrap(), limits()).unwrap()
}
#[test]
fn eigenphases_have_multiplicity_and_the_traces_of_powers() {
    // exp(i pi/4 X (x) Y) has the eigenvalues exp(i pi/4) and exp(-i pi/4) twice.
    let crossing = bell(&[1], 2);
    let expected = [phase(1, 4), phase(1, 4), phase(7, 4), phase(7, 4)];
    assert_eq!(crossing.eigenphases().unwrap(), expected);
    // The sum of the eigenvalues to every power is the trace.
    let c = crossing.context();
    for (m, trace) in crossing
        .forward()
        .trace_powers(8, c)
        .unwrap()
        .iter()
        .enumerate()
    {
        let powers = expected.map(|p| C::omega((p.numerator() as usize * m % 8) as u8));
        let sum = powers
            .iter()
            .fold(C::ZERO, |sum, x| sum.checked_add(*x).unwrap());
        assert_eq!(sum, *trace);
    }
    // Two crossings on three strands: the third power has the trace -8, so all eight cubes are
    // -1. The trace four then leaves exp(i pi/3) and exp(-i pi/3), four times each.
    let pair = bell(&[1, 2], 3);
    let traces = pair.forward().trace_powers(3, pair.context()).unwrap();
    assert_eq!(traces, [8, 4, -4, -8].map(C::integer));
    let expected = [[phase(1, 3); 4], [phase(5, 3); 4]].concat();
    assert_eq!(pair.eigenphases().unwrap(), expected);
    let c = LinearContext::new(CyclotomicRing, 2, limits()).unwrap();
    let map = |x: [i128; 4]| LinearMap::new(1, 1, &x.map(C::integer), &c).unwrap();
    let shear = Monodromy::new(map([1, 1, 0, 1]), map([1, -1, 0, 1]), &c).unwrap();
    assert_eq!(shear.eigenphases(), Err(Error::InvalidLocalSystem));
}
#[test]
fn circle_spectra_have_the_worked_values() {
    let period = 2f64.ln();
    let new =
        |phases: &[RationalPhase], cutoff| CircleSpectrum::new(period, phases, cutoff, limits());
    let trivial = new(&[phase(0, 1)], 1).unwrap();
    let expected = [-2. * PI / period, 0., 2. * PI / period];
    for (&found, expected) in trivial.frequencies().iter().zip(expected) {
        near(found, expected);
    }
    let sign = new(&[phase(1, 1)], 1).unwrap();
    for (&found, turns) in sign.frequencies().iter().zip([-1., 1., 3.]) {
        near(found, turns * PI / period);
    }
    // 3 pi / 2 is represented by -pi / 2.
    let quarter = new(&[phase(3, 2)], 0).unwrap();
    near(quarter.frequencies()[0], -PI / 2. / period);
    // (s - 1/2)((s - 1/2)^2 + w^2) at s = 3/2 for the frequencies 0, w, -w.
    let w = 2. * PI / period;
    let value = trivial
        .determinant(Complex64::new(1.5, 0.).unwrap())
        .unwrap();
    near(value.re, 1. + w * w);
    near(value.im, 0.);
    let trace = trivial.flow_trace(0.3).unwrap();
    near(trace.re, 1. + 2. * (0.3 * w).cos());
    near(trace.im, 0.);
    for bad in [0., -1., f64::NAN, f64::INFINITY] {
        let spectrum = CircleSpectrum::new(bad, &[phase(0, 1)], 1, limits());
        assert_eq!(spectrum, Err(Error::InvalidScale));
    }
    assert!(CircleSpectrum::new(1., &[phase(0, 1)], 1, entries(3)).is_ok());
    let limit = CircleSpectrum::new(1., &[phase(0, 1)], 1, entries(2));
    assert_eq!(limit, Err(Error::EvaluationLimit(Some("max_entries"))));
    let tiny = CircleSpectrum::new(1e-320, &[phase(1, 1)], 0, limits());
    assert_eq!(tiny, Err(Error::NumericalOverflow));
}
#[test]
fn circle_spectra_satisfy_poisson_summation() {
    // For even h the sum of its Fourier transform over the spectrum is the period times the
    // sum of h(j L) tr(A^j) over all integers j. The spectrum and the returns are computed
    // separately.
    let monodromy = bell(&[1], 2);
    let orbit = AbelianField::rationals().orbits_over(3).unwrap().remove(0);
    let period = orbit.period();
    let phases = monodromy.eigenphases().unwrap();
    let spectrum = CircleSpectrum::new(period, &phases, 40, limits()).unwrap();
    let traces = monodromy
        .forward()
        .trace_powers(30, monodromy.context())
        .unwrap();
    for width in [0.4f64, 1., 2.5] {
        let h = |x: f64| (-x * x / (2. * width * width)).exp();
        let transform = |w: f64| width * (2. * PI).sqrt() * (-(width * w).powi(2) / 2.).exp();
        let left: f64 = spectrum.frequencies().iter().map(|&w| transform(w)).sum();
        let right = traces.iter().enumerate().map(|(j, t)| {
            let real = CyclotomicRing.embed(t).unwrap().re;
            real * h(j as f64 * period) * if j == 0 { 1. } else { 2. }
        });
        near(left, period * right.sum::<f64>());
    }
}
#[test]
fn reduction_modulo_prime_powers_is_a_homomorphism() {
    let values = [q(1, 2), q(-3, 5), q(4, 1), q(5, 3)];
    let field = PrimeField::new(7).unwrap();
    for a in values {
        for b in values {
            let (sum, product) = (a.checked_add(b).unwrap(), a.checked_mul(b).unwrap());
            let r = |x| residue(x, 7, 2).unwrap();
            assert_eq!(r(sum), (r(a) + r(b)) % 49);
            assert_eq!(r(product), r(a) * r(b) % 49);
            // One digit is the element of the field with p elements.
            let digit = |x| residue(x, 7, 1).unwrap() as u64;
            assert_eq!(field.mul(&digit(a), &digit(b)).unwrap(), digit(product));
        }
    }
}
