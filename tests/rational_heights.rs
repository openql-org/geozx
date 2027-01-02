// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project
use geozx::{
    Cyclotomic8 as C, Error, EvaluationLimits,
    algebra::{
        rational::{Rational, RationalField},
        ring::Ring,
    },
    arithmetic_curve::*,
    representation::{LinearContext, YangBaxterOperator},
    tensor_network::Tensor,
};

fn limits() -> EvaluationLimits {
    EvaluationLimits::default()
}
fn q(n: i128, d: i128) -> Rational {
    Rational::new(n, d).unwrap()
}
fn near(a: f64, b: f64) {
    assert!((a - b).abs() < 1e-12 * (1. + a.abs()), "{a} {b}");
}
fn diagonal(a: Rational, b: Rational) -> Tensor<Rational> {
    Tensor::new(vec![2, 2], vec![a, Rational::ZERO, Rational::ZERO, b]).unwrap()
}
fn height(tensor: &Tensor<Rational>) -> ProjectiveHeight {
    ProjectiveHeight::new(tensor, limits()).unwrap()
}
fn indices(tensor: &Tensor<Rational>) -> (i128, i128) {
    let height = height(tensor);
    (height.sup_index(), height.square_index())
}
fn kronecker(a: &Tensor<Rational>, b: &Tensor<Rational>) -> Tensor<Rational> {
    let products = a.data().iter().flat_map(|x| {
        let row = b.data().iter();
        row.map(|y| x.checked_mul(*y).unwrap())
    });
    // The height does not depend on the order of the components.
    Tensor::new(vec![a.data().len(), b.data().len()], products.collect()).unwrap()
}
/// All fractions with numerators up to 6 and denominators up to 4 in absolute value.
fn small() -> Vec<Rational> {
    let pairs = (-6..=6).flat_map(|n| [1, 2, 3, 4].map(|d| q(n, d)));
    pairs.collect()
}

#[test]
fn rational_numbers_are_canonical_and_checked() {
    assert_eq!((q(-6, -4).numerator(), q(-6, -4).denominator()), (3, 2));
    assert_eq!(q(6, -4), q(-3, 2));
    assert_eq!(q(0, -7), Rational::ZERO);
    assert_eq!(q(i128::MIN, i128::MIN), Rational::ONE);
    assert_eq!(q(i128::MIN, 2).numerator(), -(1 << 126));
    assert_eq!(Rational::new(1, 0), Err(Error::ZeroDenominator));
    let overflow = Err(Error::ArithmeticOverflow);
    assert_eq!(Rational::integer(i128::MIN), overflow);
    assert_eq!(Rational::new(1, i128::MIN), overflow);
    assert_eq!(Rational::ZERO.inverse(), Err(Error::InvalidUnit));
    assert_eq!(q(-3, 5).inverse().unwrap(), q(-5, 3));
    let large = q(i128::MAX, 1);
    assert_eq!(large.checked_add(Rational::ONE), overflow);
    assert_eq!(large.checked_mul(q(2, 1)), overflow);
    assert_eq!(large.checked_add(q(1, 2)), overflow);
    assert_eq!(large.inverse().unwrap().checked_mul(q(1, 2)), overflow);
    assert_eq!(large.inverse().unwrap().checked_add(q(1, 2)), overflow);
    // Cancellation first keeps this product in range.
    assert_eq!(large.checked_mul(q(2, i128::MAX)).unwrap(), q(2, 1));
    // Field operations agree with cross multiplication.
    let field = RationalField;
    for a in small() {
        assert_eq!(field.add(&a, &a.negated()).unwrap(), Rational::ZERO);
        for b in small() {
            let (n, d) = (a.numerator(), a.denominator());
            let (m, e) = (b.numerator(), b.denominator());
            assert_eq!(field.add(&a, &b).unwrap(), q(n * e + m * d, d * e));
            assert_eq!(field.mul(&a, &b).unwrap(), q(n * m, d * e));
        }
    }
    assert_eq!(field.integer(-3).unwrap(), q(-3, 1));
}
#[test]
fn valuations_satisfy_the_product_formula() {
    // 12/5 = 2^2 * 3 / 5.
    let x = q(12, 5);
    let found = [2, 3, 5, 7].map(|p| valuation(x, p).unwrap());
    assert_eq!(found, [Some(2), Some(1), Some(-1), Some(0)]);
    for p in [0, 1, 4] {
        assert_eq!(valuation(x, p), Err(Error::InvalidModulus));
    }
    assert_eq!(valuation(Rational::ZERO, 3), Ok(None));
    let zero = prime_valuations(Rational::ZERO, limits());
    assert_eq!(zero, Err(Error::UnsupportedCoefficient));
    let places = prime_valuations(x, limits()).unwrap();
    let pairs: Vec<_> = places.iter().map(|v| (v.prime(), v.valuation())).collect();
    assert_eq!(pairs, [(2, 2), (3, 1), (5, -1)]);
    // Without the place over five the product is 1/5.
    let partial = absolute_value_product(x, &places[..2]).unwrap();
    assert_eq!(partial, q(1, 5));
    assert!(
        prime_valuations(Rational::ONE, limits())
            .unwrap()
            .is_empty()
    );
    for x in small() {
        if x == Rational::ZERO {
            continue;
        }
        let places = prime_valuations(x, limits()).unwrap();
        assert_eq!(absolute_value_product(x, &places).unwrap(), Rational::ONE);
        let real = (x.numerator().abs() as f64 / x.denominator() as f64).log2();
        let finite: f64 = places.iter().map(PrimeValuation::log_absolute_value).sum();
        near(real + finite, 0.);
        for y in small() {
            for p in [2, 3, 5] {
                let v = |z| valuation(z, p).unwrap().unwrap_or(i64::MAX);
                let sum = x.checked_add(y).unwrap();
                assert!(v(sum) >= v(x).min(v(y)));
                if y != Rational::ZERO {
                    assert_eq!(v(x.checked_mul(y).unwrap()), v(x) + v(y));
                }
            }
        }
    }
}
#[test]
fn factorization_work_is_bounded() {
    // The prime 1000003 is certain after the trial divisors 3, 5, ..., 1001 and itself.
    let x = q(1_000_003, 4);
    let limited = |max_work| {
        let limits = EvaluationLimits {
            max_work,
            ..limits()
        };
        prime_valuations(x, limits)
    };
    assert_eq!(limited(499), Err(Error::EvaluationLimit(Some("max_work"))));
    let places = limited(500).unwrap();
    assert_eq!(places.len(), 2);
    assert_eq!((places[1].prime(), places[1].valuation()), (1_000_003, 1));
}
#[test]
fn heights_come_from_primitive_coordinates() {
    let t = diagonal(Rational::ONE, q(2, 3));
    let found = height(&t);
    assert_eq!(found.primitive(), [3, 0, 0, 2]);
    assert_eq!((found.sup_index(), found.square_index()), (3, 13));
    near(found.sup(), 3f64.log2());
    near(found.euclidean(), 13f64.log2() / 2.);
    assert_eq!(indices(&kronecker(&t, &t)), (9, 169));
    let identity = diagonal(Rational::ONE, Rational::ONE);
    assert_eq!(indices(&identity), (1, 2));
    assert_eq!(height(&identity).sup(), 0.);
    near(height(&identity).euclidean(), 0.5);
    assert_eq!(indices(&diagonal(Rational::ONE, q(101, 103))), (103, 20810));
    // A change of basis by diag(100, 1) does change the height.
    assert_eq!(indices(&diagonal(q(100, 1), Rational::ONE)), (100, 10001));
}
#[test]
fn heights_are_projective_and_additive() {
    let values = small();
    let mut count = 0;
    for &a in &values {
        for &b in values.iter().step_by(3) {
            if a == Rational::ZERO && b == Rational::ZERO {
                continue;
            }
            let t = diagonal(a, b);
            let expected = height(&t);
            let scaled = t.map(|x| x.checked_mul(q(-7, 11))).unwrap();
            assert_eq!(height(&scaled), expected);
            // Independently, the maxima at all primes and at infinity.
            let mut finite = 0.;
            for p in [2, 3, 5] {
                let entries = [a, b].map(|x| valuation(x, p).unwrap());
                let least = entries.into_iter().flatten().min().unwrap();
                finite -= least as f64 * f64::from(p).log2();
            }
            let real = [a, b].map(|x| (x.numerator() as f64 / x.denominator() as f64).abs());
            near(expected.sup(), finite + real[0].max(real[1]).log2());
            near(expected.euclidean(), finite + real[0].hypot(real[1]).log2());
            let other = diagonal(q(5, 4), q(-3, 2));
            let (sup, square) = indices(&other);
            let product = indices(&kronecker(&t, &other));
            let expected = (expected.sup_index() * sup, expected.square_index() * square);
            assert_eq!(product, expected);
            count += 1;
        }
    }
    assert!(count > 500);
}
#[test]
fn dyadic_matrices_have_the_height_of_their_cut_prices() {
    // Over the cyclotomic field the index is the square of the sum of squares.
    for (a, b, c) in [(1, 3, 2), (6, 10, -4), (0, 5, 7)] {
        let rational = vec![q(a, 4), q(b, 2), q(c, 1), Rational::ONE];
        let rational = height(&Tensor::new(vec![2, 2], rational).unwrap());
        let dyadic = [(a, 2), (b, 1), (c, 0), (1, 0)].map(|(n, e)| C::new([n, 0, 0, 0], e));
        let dyadic = Tensor::new(vec![2, 2], dyadic.to_vec()).unwrap();
        let prices = CutPrices::new(&dyadic, &[true, false], limits()).unwrap();
        assert_eq!(prices.height_index(), rational.square_index().pow(2));
        near(prices.height(), rational.euclidean());
    }
}
#[test]
fn invalid_heights_and_limits_are_rejected() {
    let new = |data: Vec<Rational>, max_entries| {
        let limits = EvaluationLimits {
            max_entries,
            ..limits()
        };
        ProjectiveHeight::new(&Tensor::new(vec![data.len()], data).unwrap(), limits)
    };
    let zero = new(vec![Rational::ZERO; 2], 2);
    assert_eq!(zero, Err(Error::UnsupportedCoefficient));
    assert!(new(vec![Rational::ONE; 2], 2).is_ok());
    assert_eq!(
        new(vec![Rational::ONE; 2], 1),
        Err(Error::EvaluationLimit(Some("max_entries")))
    );
    let overflow = Err(Error::ArithmeticOverflow);
    let large = i128::MAX;
    // The common denominator, a primitive coordinate, and the sum of squares.
    assert_eq!(new(vec![q(1, large), q(1, large - 1)], 2), overflow);
    assert_eq!(new(vec![q(1, 2), q(large, 1)], 2), overflow);
    assert_eq!(new(vec![Rational::ONE, q(1 << 64, 1)], 2), overflow);
}
#[test]
fn rational_coefficients_work_in_braid_representations() {
    // The swap over Q: trace 2 on a plane, and the identity as its square.
    let context = LinearContext::new(RationalField, 2, limits()).unwrap();
    let swap = YangBaxterOperator::swap(&context).unwrap();
    assert_eq!(swap.forward().trace().unwrap(), q(2, 1));
    let rank = swap.forward().tensor().data().iter();
    assert_eq!(rank.filter(|&&x| x == Rational::ONE).count(), 4);
}
