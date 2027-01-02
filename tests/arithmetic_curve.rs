// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project
#[path = "common/random.rs"]
mod random;
use geozx::{
    Cyclotomic8 as C, Error, EvaluationLimits,
    algebra::ring::{CyclotomicRing, Ring},
    arithmetic_curve::*,
    tensor_network::Tensor,
};
use random::Random;
use std::f64::consts::{LN_2, PI};

fn limits() -> EvaluationLimits {
    EvaluationLimits::default()
}
fn near(a: f64, b: f64) {
    assert!((a - b).abs() < 1e-9 * (1. + a.abs()), "{a} {b}");
}
fn field(modulus: u32, fixing: &[u32]) -> AbelianField {
    AbelianField::new(modulus, fixing, 1000).unwrap()
}
/// (e, f) of every place over p.
fn types(field: &AbelianField, p: u32) -> Vec<(u32, u32)> {
    let orbits = field.orbits_over(p).unwrap();
    for orbit in &orbits {
        assert_eq!(orbit.prime(), p);
        // All inertia orbits of one place have the same size.
        let sizes = orbit.inertia_orbits().iter().map(Vec::len);
        assert!(sizes.clone().all(|s| s == orbit.ramification() as usize));
        near(
            orbit.period(),
            f64::from(p.pow(orbit.residue_degree())).ln(),
        );
    }
    let mut sheets: Vec<_> = orbits
        .iter()
        .flat_map(|o| o.inertia_orbits().concat())
        .collect();
    sheets.sort_unstable();
    assert!(sheets.iter().copied().eq(0..field.degree()));
    let pair = |o: &ClosedOrbit| (o.ramification(), o.residue_degree());
    orbits.iter().map(pair).collect()
}

#[test]
fn quadratic_orbits_follow_the_squares() {
    // Fields by discriminant d, given by the units with Kronecker symbol one.
    let fields = [
        (-4i64, field(4, &[])),
        (5, field(5, &[4])),
        (8, field(8, &[7])),
        (-8, field(8, &[3])),
        (-3, field(3, &[])),
        (-7, field(7, &[2])),
        (12, field(12, &[11])),
    ];
    for (d, field) in fields {
        assert_eq!(field.degree(), 2);
        for p in [3u32, 5, 7, 11, 13, 17, 19, 23, 29] {
            // For odd p the number of roots of x^2 = d decides the splitting.
            let roots = (0..i64::from(p)).filter(|x| (x * x - d) % i64::from(p) == 0);
            let expected = match roots.count() {
                0 => vec![(1, 2)],
                1 => vec![(2, 1)],
                _ => vec![(1, 1); 2],
            };
            assert_eq!(types(&field, p), expected, "{d} {p}");
        }
        let at_two = match d.rem_euclid(8) {
            1 => vec![(1, 1); 2],
            5 => vec![(1, 2)],
            _ => vec![(2, 1)],
        };
        assert_eq!(types(&field, 2), at_two, "{d}");
        let places = if d > 0 { 2 } else { 1 };
        assert_eq!(field.fixed_points().len(), places);
    }
}
#[test]
fn frobenius_moves_the_sheets_in_order() {
    // Powers of three modulo seven are 1, 3, 2, 6, 4, 5, and the sheet of a unit u is u - 1.
    let seventh = field(7, &[]);
    let orbit = &seventh.orbits_over(3).unwrap()[0];
    let cycle: Vec<_> = orbit.inertia_orbits().iter().map(|o| o[0]).collect();
    assert_eq!(cycle, [0, 2, 1, 5, 3, 4]);
    // In the 20th field two has e = phi(4) = 2 and f = 4, the order of two modulo five.
    // Five has e = 4 and f = 1, in two places, and 41 splits completely.
    let field = field(20, &[]);
    assert_eq!(types(&field, 2), [(2, 4)]);
    assert_eq!(types(&field, 5), [(4, 1); 2]);
    assert_eq!(types(&field, 41), [(1, 1); 8]);
    // Inertia at two consists of the units 1 and 11, which are one modulo five.
    let units =
        |sheets: &[usize]| -> Vec<u32> { sheets.iter().map(|&s| field.sheets()[s][0]).collect() };
    let orbit = &field.orbits_over(2).unwrap()[0];
    let cycle: Vec<_> = orbit.inertia_orbits().iter().map(|o| units(o)).collect();
    // A lift of Frobenius is two modulo five and one modulo four: 17.
    assert_eq!(cycle, [vec![1, 11], vec![7, 17], vec![9, 19], vec![3, 13]]);
    assert!(field.fixed_points().iter().all(|o| o.len() == 2));
    assert_eq!(field.modulus(), 20);
}
#[test]
fn return_times_count_prime_powers() {
    // For Q the periods sum to log lcm(1, ..., X), and each return has a prime power norm.
    let returns = AbelianField::rationals().returns(100, limits()).unwrap();
    let lcm = (1..=100u32).fold(1f64, |lcm, n| {
        let power = (2..=n).find(|d| n % d == 0).filter(|p| {
            let mut m = n;
            while m % p == 0 {
                m /= p;
            }
            m == 1
        });
        lcm * power.map_or(1., f64::from)
    });
    near(returns.iter().map(Return::period).sum(), lcm.ln());
    assert_eq!(returns.len(), 25 + 10);
    let four = returns[1];
    assert_eq!((four.prime, four.rounds, four.place), (2, 2, 0));
    near(four.time(), 2. * LN_2);
    near(four.weight(), LN_2 / 2.);
    // For a field that is unramified at p, the returns of norm m = p^k have total period
    // log p times the sum of the characters of its Galois group at m.
    let (real, all) = (field(13, &[12]), field(13, &[]));
    for (field, trivial) in [(&real, [1, 12].as_slice()), (&all, &[1])] {
        for (p, m, exponent) in [(2, 4, 2), (2, 64, 6), (3, 27, 3), (5, 25, 2), (5, 625, 4)] {
            let returns = field.returns(625, limits()).unwrap();
            let periods = returns
                .iter()
                .filter(|r| r.prime == p && r.residue_degree * r.rounds == exponent);
            let characters = if trivial.contains(&(m % 13)) {
                field.degree() as f64
            } else {
                0.
            };
            near(
                periods.map(Return::period).sum(),
                characters * f64::from(p).ln(),
            );
        }
    }
}
/// Simpson's rule.
fn integral(from: f64, to: f64, f: impl Fn(f64) -> f64) -> f64 {
    let steps = 20_000;
    let h = (to - from) / f64::from(steps);
    let weight = |k| match k {
        0 => 1.,
        k if k == steps => 1.,
        k => f64::from(2 + 2 * (k % 2)),
    };
    let terms = (0..=steps).map(|k| weight(k) * f(from + h * f64::from(k)));
    terms.sum::<f64>() * h / 3.
}
#[test]
fn rational_returns_satisfy_the_explicit_formula() {
    // Weil's explicit formula for zeta, with a test supported on [a, b] in x > 0. The zeros
    // are 1/2 + it for these known ordinates t, and their conjugates.
    let zeros = [
        14.134725142,
        21.022039639,
        25.010857580,
        30.424876126,
        32.935061588,
        37.586178159,
        40.918719012,
        43.327073281,
        48.005150881,
        49.773832478,
    ];
    for (a, b) in [(0.4, 3.4), (1., 4.5)] {
        let h = |x: f64| {
            if x <= a || x >= b {
                0.
            } else {
                (PI * (x - a) / (b - a)).sin().powi(8)
            }
        };
        let returns = AbelianField::rationals().returns(100, limits()).unwrap();
        let finite: f64 = returns.iter().map(|r| r.weight() * h(r.time())).sum();
        let real = integral(a, b, |x| (-x / 2.).exp() * h(x) / (1. - (-2. * x).exp()));
        let poles = integral(a, b, |x| 2. * (x / 2.).cosh() * h(x));
        let zeros = zeros
            .iter()
            .map(|t| integral(a, b, |x| 2. * (t * x).cos() * h(x)));
        let difference = finite + real - poles + zeros.sum::<f64>();
        assert!(difference.abs() < 1e-5 && finite > 0.5, "{difference}");
    }
}
#[test]
fn fiber_products_have_compositum_components() {
    let gauss = field(4, &[]);
    let five = field(5, &[4]);
    let (count, both) = gauss.fiber_product(&five, 20).unwrap();
    assert_eq!((count, both.degree(), both.modulus()), (1, 4, 20));
    // A quadratic cover pulled back along itself splits into two copies.
    assert_eq!(gauss.fiber_product(&gauss, 4).unwrap(), (2, gauss.clone()));
    // Q(i, sqrt 2) and Q(sqrt -2, sqrt 5) intersect in Q(sqrt -2), so there are two
    // components of degree eight.
    let eighth = field(8, &[]);
    let (_, mixed) = field(8, &[3]).fiber_product(&five, 40).unwrap();
    let (count, all) = eighth.fiber_product(&mixed, 40).unwrap();
    assert_eq!((count, all.degree()), (2, 8));
    let trivial = AbelianField::rationals();
    assert_eq!(trivial.degree(), 1);
    assert_eq!(
        trivial.fiber_product(&eighth, 8).unwrap(),
        (1, eighth.clone())
    );
    let limit = Err(Error::EvaluationLimit(Some("max_modulus")));
    assert_eq!(gauss.fiber_product(&five, 19), limit);
    let large = |n| AbelianField::new(n, &[], 70_000).unwrap();
    assert_eq!(
        large(65_537).fiber_product(&large(65_536), u32::MAX),
        Err(Error::EvaluationLimit(None))
    );
}
#[test]
fn invalid_fields_and_limits_are_rejected() {
    let new = |n, fixing: &[u32], max| AbelianField::new(n, fixing, max);
    assert_eq!(new(0, &[], 9), Err(Error::InvalidNumberField));
    assert_eq!(new(9, &[2, 3], 9), Err(Error::InvalidNumberField));
    assert_eq!(
        new(9, &[2], 8),
        Err(Error::EvaluationLimit(Some("max_modulus")))
    );
    assert_eq!(new(9, &[2], 9).unwrap().degree(), 1);
    let gauss = field(4, &[]);
    for composite in [0, 1, 15] {
        assert_eq!(gauss.orbits_over(composite), Err(Error::InvalidModulus));
    }
    // Ten, plus four for each of the primes 2, 3, 5, 7.
    let limited = |max_work| {
        let limits = EvaluationLimits {
            max_work,
            ..limits()
        };
        gauss.returns(10, limits)
    };
    // Norms 2, 4, 8 over two, 5 twice, and 9.
    assert_eq!(limited(26).unwrap().len(), 6);
    for work in [25, 9] {
        assert_eq!(limited(work), Err(Error::EvaluationLimit(Some("max_work"))));
    }
    assert!(gauss.returns(1, limits()).unwrap().is_empty());
}

fn element(c: [i128; 4]) -> C {
    C::new(c, 0)
}
fn matrix(rows: usize, data: &[C]) -> Tensor<C> {
    Tensor::new(vec![rows, data.len() / rows], data.to_vec()).unwrap()
}
fn prices(tensor: &Tensor<C>) -> CutPrices {
    CutPrices::new(tensor, &[true, false], limits()).unwrap()
}
/// (p, e, f, valuations) of every listed place.
fn places(prices: &CutPrices) -> Vec<(u64, u32, u32, Vec<i64>)> {
    let places = prices.places().iter();
    places
        .map(|v| {
            (
                v.prime(),
                v.ramification(),
                v.residue_degree(),
                v.valuations().to_vec(),
            )
        })
        .collect()
}
fn diagonal(entries: &[C]) -> Tensor<C> {
    let n = entries.len();
    let mut data = vec![C::ZERO; n * n];
    for (k, &x) in entries.iter().enumerate() {
        data[k * n + k] = x;
    }
    matrix(n, &data)
}
#[test]
fn a_prime_on_the_diagonal_has_the_expected_gap() {
    // diag(1, p): the weighted gaps over p add up to log2(2 / (1 + p^-s)), since the local
    // degrees add up to one. The residue of p modulo eight decides the splitting.
    for (p, count, f) in [(3, 2, 2), (5, 2, 2), (7, 2, 2), (17, 4, 1), (41, 4, 1)] {
        let prices = prices(&diagonal(&[C::ONE, C::integer(p)]));
        assert_eq!(places(&prices), vec![(p as u64, 1, f, vec![0, 1]); count]);
        for scale in [0.5, 1., 3.] {
            let gap = |d: f64| d * (2. / (1. + (p as f64).powf(-scale / d))).log2();
            near(prices.total_gap(1., scale).unwrap(), gap(1.));
            near(prices.total_gap(2.5, scale).unwrap(), gap(2.5));
            let local = &prices.places()[0];
            let price = 2.5 * (1. + (p as f64).powf(-scale / 2.5)).log2();
            near(local.price(2.5, scale).unwrap(), price);
        }
        near(prices.height(), ((1 + p * p) as f64).log2() / 2.);
    }
    let two = prices(&diagonal(&[C::ONE, C::integer(2)]));
    assert_eq!(places(&two), [(2, 4, 1, vec![0, 4])]);
    near(two.total_gap(1., 1.).unwrap(), (4f64 / 3.).log2());
    near(two.price(3.).unwrap(), 3.);
}
#[test]
fn elements_of_prime_norm_lie_at_one_place() {
    // zeta - 2 has norm 2^4 + 1 = 17, 1 + sqrt(-2) has norm 3^2, 2 - i has norm 5^2, and
    // 3 + sqrt(2) has norm 7^2. Products with the conjugates are rational primes.
    let cases = [
        (17, 1, [-2, 1, 0, 0]),
        (3, 2, [1, 1, 0, 1]),
        (5, 2, [2, 0, -1, 0]),
        (7, 2, [3, 1, 0, -1]),
    ];
    for (p, f, c) in cases {
        let x = element(c);
        let found = prices(&diagonal(&[x, C::ONE]));
        assert_eq!(places(&found), [(p, 1, f, vec![0, 1])]);
        let square = x.checked_mul(x).unwrap();
        let found = prices(&diagonal(&[square, x]));
        assert_eq!(places(&found), [(p, 1, f, vec![1, 2])]);
        // The conjugate lies at the other place, or at another one of four.
        let conjugate = if p == 7 {
            element([3, -1, 0, 1])
        } else {
            x.conjugate().unwrap()
        };
        let found = prices(&diagonal(&[x, conjugate]));
        let expected = vec![(p, 1, f, vec![0, 1]); 2];
        assert_eq!(places(&found), expected);
    }
    // The uniformizer 1 - zeta at two.
    let found = prices(&matrix(1, &[element([1, -1, 0, 0])]));
    assert_eq!(places(&found), [(2, 4, 1, vec![1])]);
    near(found.places()[0].log_norm(), -0.25);
    assert_eq!((found.height_index(), found.rank()), (1, 1));
}
#[test]
fn elementary_divisors_divide_each_other() {
    // diag(2, 3) and diag(4, 6) are equivalent to diag(1, 6) and diag(2, 12).
    let pair = |a, b| places(&prices(&diagonal(&[C::integer(a), C::integer(b)])));
    let three = |v: [i64; 2]| vec![(3, 1, 2, v.to_vec()); 2];
    let expected = |two: [i64; 2]| [vec![(2, 4, 1, two.to_vec())], three([0, 1])].concat();
    assert_eq!(pair(2, 3), expected([0, 4]));
    assert_eq!(pair(4, 6), expected([4, 8]));
    // Dyadic denominators: diag(1/4, 1) has valuations -8 and 0 at two.
    let quarter = C::new([1, 0, 0, 0], 2);
    let found = prices(&diagonal(&[C::ONE, quarter]));
    assert_eq!(places(&found), [(2, 4, 1, vec![-8, 0])]);
    near(found.places()[0].log_norm(), 2.);
    let divisors = found.divisors();
    assert_eq!(divisors[0].exponent(), 2);
    assert_eq!(divisors[1].exponent(), 0);
}
#[test]
fn random_products_keep_their_divisors() {
    let ring = CyclotomicRing;
    let mut random = Random(41);
    let small = |random: &mut Random| element([0; 4].map(|_: i128| random.below(3) as i128 - 1));
    let factors = [
        element([1, -1, 0, 0]),
        element([-2, 1, 0, 0]),
        element([1, 1, 0, 1]),
        C::integer(5),
        C::ONE,
    ];
    for round in 0..60 {
        let (rows, columns) = (2 + random.below(3), 2 + random.below(3));
        let rank = 1 + random.below(rows.min(columns));
        // Each divisor is a product of the earlier one and a random factor.
        let mut divisors = vec![];
        let mut last = C::ONE;
        for _ in 0..rank {
            last = last.checked_mul(factors[random.below(5)]).unwrap();
            divisors.push(last);
        }
        let mut data = vec![vec![C::ZERO; columns]; rows];
        for (k, &x) in divisors.iter().enumerate() {
            data[k][k] = x;
        }
        for _ in 0..4 {
            let q = small(&mut random);
            let (a, b) = (random.below(rows), random.below(rows));
            if a != b {
                for c in 0..columns {
                    let moved = ring.mul(&q, &data[b][c]).unwrap();
                    data[a][c] = ring.add(&data[a][c], &moved).unwrap();
                }
            }
            let q = small(&mut random);
            let (a, b) = (random.below(columns), random.below(columns));
            if a != b {
                for row in &mut data {
                    let moved = ring.mul(&q, &row[b]).unwrap();
                    row[a] = ring.add(&row[a], &moved).unwrap();
                }
            }
        }
        let tensor = matrix(rows, &data.concat());
        let found = prices(&tensor);
        assert_eq!(found.rank(), rank, "{round}");
        let rows_first = tensor.flattening_rank(&ring, &[true, false], 1 << 20);
        assert_eq!(rows_first.unwrap(), rank);
        let expected = prices(&diagonal(&divisors));
        assert_eq!(places(&found), places(&expected), "{round}");
        // The bounds of the contract, in exact and in rounded form.
        assert!(found.height_index() >= (rank * rank) as i128);
        for (distance, scale) in [(1., 1.), (0.25, 2.), (4., 0.5), (0., 1.)] {
            let gap = found.total_gap(distance, scale).unwrap();
            assert!(gap >= 0. && gap <= found.gap_bound(scale).unwrap() + 1e-9);
        }
        // Scalars do not change the height or the gaps, and neither does transposition.
        let scalar = factors[random.below(5)];
        let scaled = tensor.map(|x| x.checked_mul(scalar)).unwrap();
        let scaled = prices(&scaled);
        assert_eq!(scaled.height_index(), found.height_index());
        near(
            scaled.total_gap(1., 1.).unwrap(),
            found.total_gap(1., 1.).unwrap(),
        );
        let transposed = CutPrices::new(&tensor, &[false, true], limits()).unwrap();
        assert_eq!(places(&transposed), places(&found));
    }
}
#[test]
fn prices_add_on_tensor_products() {
    let a = diagonal(&[C::ONE, C::integer(3)]);
    let b = diagonal(&[element([1, 1, 0, 1]), C::integer(6), C::integer(12)]);
    let mut data = vec![];
    for x in a.data().chunks(2) {
        for y in b.data().chunks(3) {
            for &p in x {
                data.extend(y.iter().map(|&q| p.checked_mul(q).unwrap()));
            }
        }
    }
    let product = prices(&matrix(6, &data));
    let (a, b) = (prices(&a), prices(&b));
    near(product.height(), a.height() + b.height());
    let gap = |prices: &CutPrices| prices.total_gap(0.7, 1.3).unwrap();
    near(gap(&product), gap(&a) + gap(&b));
    // The four axes of the pair of matrices give the same flattening.
    let grouped = Tensor::new(vec![2, 3, 2, 3], data).unwrap();
    let rows = [true, true, false, false];
    let grouped = CutPrices::new(&grouped, &rows, limits()).unwrap();
    assert_eq!(grouped, product);
}
#[test]
fn unitary_heights_measure_denominators_at_two() {
    // All absolute values of a unitary are one at infinity and at odd places, so its height
    // is log2(rank) / 2 plus the denominator exponent at two.
    let h = C::inv_sqrt_two();
    let hadamard = [h, h, h, h.checked_neg().unwrap()];
    let times = |a: [C; 4], b: [C; 4]| {
        let dot = |r: usize, c: usize| {
            let left = a[2 * r].checked_mul(b[c]).unwrap();
            left.checked_add(a[2 * r + 1].checked_mul(b[2 + c]).unwrap())
                .unwrap()
        };
        [dot(0, 0), dot(0, 1), dot(1, 0), dot(1, 1)]
    };
    let step = times([C::ONE, C::ZERO, C::ZERO, C::omega(1)], hadamard);
    let mut word = hadamard;
    let found = prices(&matrix(2, &word));
    // H has the divisors 1/sqrt(2) and sqrt(2), and height 1/2 + 1/2.
    assert_eq!(places(&found), [(2, 4, 1, vec![-2, 2])]);
    assert_eq!(found.height_index(), 16);
    for _ in 0..12 {
        word = times(word, step);
        let found = prices(&matrix(2, &word));
        assert_eq!(found.places().len(), 1);
        let valuations = found.places()[0].valuations();
        // The determinant is a unit.
        assert_eq!(valuations[0], -valuations[1]);
        assert_eq!(found.height_index(), 1 << (2 - valuations[0]));
        near(found.gap_bound(2.).unwrap(), -valuations[0] as f64 / 2.);
    }
}
#[test]
fn flattenings_follow_the_marked_axes() {
    // e_000 + 3 e_101 + 5 e_011 has the rows (1, 0, 0, 5) and (0, 3, 0, 0) for axis zero
    // against the axes one and two, in the order 00, 01, 10, 11.
    let mut data = vec![C::ZERO; 8];
    data[0] = C::ONE;
    data[5] = C::integer(3);
    data[3] = C::integer(5);
    let tensor = Tensor::new(vec![2, 2, 2], data).unwrap();
    let cut = |rows: &[bool]| CutPrices::new(&tensor, rows, limits());
    let first = cut(&[true, false, false]).unwrap();
    assert_eq!(places(&first), vec![(3, 1, 2, vec![0, 1]); 2]);
    // Axis one: rows (1, 0, 0, 3) and (0, 5, 0, 0).
    let second = cut(&[false, true, false]).unwrap();
    assert_eq!(places(&second), vec![(5, 1, 2, vec![0, 1]); 2]);
    // All axes on one side give one row with a unit entry and no gap.
    let all = cut(&[true; 3]).unwrap();
    assert_eq!((all.rank(), all.places().len()), (1, 0));
    assert_eq!(all.height_index(), 35 * 35);
    assert_eq!(cut(&[true, false]), Err(Error::InvalidCut));
}
#[test]
fn matrix_limits_and_scales_are_checked() {
    let tensor = diagonal(&[C::ONE, C::integer(3)]);
    let limited = |max_entries, max_work| {
        let limits = EvaluationLimits {
            max_entries,
            max_work,
            ..limits()
        };
        CutPrices::new(&tensor, &[true, false], limits)
    };
    // Four entries and then one for the pivots, one trial divisor, and six for the roots.
    assert!(limited(4, 12).is_ok());
    for (entries, work) in [(3, 12), (4, 11), (4, 5), (4, 4), (4, 3)] {
        let name = match entries {
            3 => "max_entries",
            _ => "max_work",
        };
        assert_eq!(
            limited(entries, work),
            Err(Error::EvaluationLimit(Some(name)))
        );
    }
    let zero = matrix(1, &[C::ZERO]);
    let new = |tensor: &Tensor<C>| CutPrices::new(tensor, &[true, false], limits());
    assert_eq!(new(&zero), Err(Error::UnsupportedCoefficient));
    let overflow = Err(Error::ArithmeticOverflow);
    assert_eq!(new(&matrix(1, &[C::integer(1 << 40)])), overflow);
    assert_eq!(new(&matrix(1, &[C::integer(1 << 70)])), overflow);
    let tiny = C::new([1, 0, 0, 0], 130);
    assert_eq!(new(&matrix(1, &[tiny, C::ONE])), overflow);

    let found = prices(&diagonal(&[C::integer(9), C::ONE, C::ONE, C::ONE, C::ONE]));
    let place = &found.places()[0];
    let invalid = Err(Error::InvalidScale);
    for distance in [-1., f64::NAN, f64::INFINITY] {
        assert_eq!(found.price(distance), invalid);
        assert_eq!(place.gap(distance, 1.), invalid);
    }
    for scale in [0., -1., f64::NAN, f64::INFINITY] {
        assert_eq!(found.gap_bound(scale), invalid);
        assert_eq!(found.total_gap(1., scale), invalid);
        assert_eq!(place.price(1., scale), invalid);
    }
    assert_eq!(found.price(1e308), Err(Error::GeometryOverflow));
    // Coincident sites have no geometric price, and a small distance has the gap
    // d log2(5 / 4) in the limit.
    assert_eq!(found.price(0.), Ok(0.));
    assert_eq!(place.gap(0., 1.), Ok(0.));
    near(place.gap(1e-320, 1.).unwrap(), 0.);
    near(place.gap(0.01, 1.).unwrap(), 0.01 * 1.25f64.log2());
}
