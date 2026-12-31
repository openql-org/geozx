// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use geozx::{
    diagram::{DiagramBuilder, DiagramLimits},
    numeric::*,
    *,
};
#[test]
fn numerical_domains_are_explicit_and_reject_nonfinite_ranges() {
    for (re, im) in [(f64::INFINITY, 0.), (0., f64::NAN)] {
        assert_eq!(Complex64::new(re, im), Err(Error::NumericalOverflow));
    }
    assert_eq!(
        Complex64 {
            re: f64::MAX,
            im: 0.
        }
        .checked_mul(Complex64 { re: 2., im: 0. }),
        Err(Error::NumericalOverflow)
    );
    assert_eq!(
        Complex64 {
            re: f64::MAX,
            im: 0.
        }
        .checked_add(Complex64 {
            re: f64::MAX,
            im: 0.
        }),
        Err(Error::NumericalOverflow)
    );
    assert_eq!(
        Complex64::ZERO.checked_add(Complex64::ONE).unwrap(),
        Complex64::ONE
    );
    let mut graph = Graph::default();
    graph
        .multiply_scalar(Cyclotomic8::new([1, 0, 0, 0], u32::MAX))
        .unwrap();
    assert_eq!(
        evaluate_complex(&graph, EvaluationLimits::default()),
        Err(Error::NumericalOverflow)
    );
    for sqrt2_power in [-100000, 100000] {
        assert_eq!(
            GlobalFactor {
                sqrt2_power,
                phase: RationalPhase::ZERO
            }
            .to_complex(),
            Err(Error::NumericalOverflow)
        );
    }
}
#[test]
fn diagram_parts_and_numerical_matrix_boundaries_preserve_identity() {
    let space = EuclideanSpace::new(0);
    let diagram = DiagramBuilder::new(space, vec![], DiagramLimits::default())
        .unwrap()
        .finish();
    assert_eq!(diagram.factor(), GlobalFactor::ONE);
    let matrix = diagram
        .evaluate_complex(EvaluationLimits::default())
        .unwrap();
    assert_eq!(matrix.data(), &[Complex64::ONE]);
    assert_eq!(matrix.get(0, 0), Some(Complex64::ONE));
    assert_eq!(matrix.get(1, 0), None);
    assert_eq!(matrix.get(0, 1), None);
    let (graph, factor) = diagram.into_parts();
    assert_eq!(graph, Graph::default());
    assert_eq!(factor, GlobalFactor::ONE);
}

#[test]
fn cyclotomic_coefficients_match_independent_cartesian_values_and_dyadic_scale() {
    // (3+5*w+7*i+11*w^3)/4, w=exp(i*pi/4).
    let mut graph = Graph::default();
    graph
        .multiply_scalar(Cyclotomic8::new([3, 5, 7, 11], 2))
        .unwrap();
    let z = evaluate_complex(&graph, EvaluationLimits::default())
        .unwrap()
        .get(0, 0)
        .unwrap();
    assert!((z.re - (3. - 3. * std::f64::consts::SQRT_2) / 4.).abs() < 1e-14);
    assert!((z.im - (7. + 8. * std::f64::consts::SQRT_2) / 4.).abs() < 1e-14);
    for (power, expected) in [(6, 8.), (-6, 0.125)] {
        let z = GlobalFactor {
            sqrt2_power: power,
            phase: RationalPhase::ZERO,
        }
        .to_complex()
        .unwrap();
        assert_eq!(
            z,
            Complex64 {
                re: expected,
                im: 0.
            }
        );
    }
}
#[test]
fn pell_coefficient_cancellation_does_not_invent_a_large_component() {
    let p = 1_023_286_908_188_737i128;
    let q = 723_573_111_879_672i128;
    assert_eq!(p * p - 2 * q * q, 1);
    let mut graph = Graph::default();
    graph
        .multiply_scalar(Cyclotomic8::new([p, -q, 0, q], 0))
        .unwrap();
    let z = evaluate_complex(&graph, EvaluationLimits::default())
        .unwrap()
        .get(0, 0)
        .unwrap();
    // Rationalization uses the exact Pell identity, independent of the converter.
    let expected = 1. / (p as f64 + std::f64::consts::SQRT_2 * q as f64);
    assert!(
        (z.re - expected).abs() < expected * 1e-14,
        "{} versus {expected}",
        z.re
    );
    assert_eq!(z.im, 0.);
}

#[test]
fn cancellation_in_both_components_and_unrecoverable_precision_are_explicit() {
    let evaluate_scalar = |value| {
        let mut graph = Graph::default();
        graph.multiply_scalar(value).unwrap();
        evaluate_complex(&graph, EvaluationLimits::default())
    };
    let p = 1_023_286_908_188_737i128;
    let q = 723_573_111_879_672i128;
    let z = evaluate_scalar(Cyclotomic8::new([0, -q, p, -q], 0))
        .unwrap()
        .get(0, 0)
        .unwrap();
    let expected = 1. / (p as f64 + std::f64::consts::SQRT_2 * q as f64);
    assert_eq!(z.re, 0.);
    assert!((z.im - expected).abs() < expected * 1e-14);
    assert_eq!(
        evaluate_scalar(Cyclotomic8::new([p, -q, 0, q], 1074)),
        Err(Error::NumericalOverflow)
    );
    let (mut p, mut q) = (1i128, 0i128);
    for _ in 0..60 {
        (p, q) = (p + 2 * q, p + q);
    }
    assert_eq!(
        evaluate_scalar(Cyclotomic8::new([p, -q, 0, q], 0)),
        Err(Error::NumericalPrecisionLoss)
    );
    // Keep b-d=1 exact before converting large integer coefficients to f64.
    let z = evaluate_scalar(Cyclotomic8::new([0, i128::MAX, 0, i128::MAX - 1], 0))
        .unwrap()
        .get(0, 0)
        .unwrap();
    assert_eq!(z.re, std::f64::consts::FRAC_1_SQRT_2);
    assert!(z.im > 0.);
    let z = evaluate_scalar(Cyclotomic8::new([0, i128::MIN, 0, i128::MAX], 0))
        .unwrap()
        .get(0, 0)
        .unwrap();
    assert!(z.re < 0.);
    assert_eq!(z.im, -std::f64::consts::FRAC_1_SQRT_2);
}

#[test]
fn moderate_and_severe_cancellation_have_consistent_relative_accuracy() {
    // (sqrt(2)-1)^k = a+b*sqrt(2), obtained by integer recurrence.
    // The independent oracle uses its reciprocal, avoiding subtraction entirely.
    let (mut a, mut b) = (1i128, 0i128);
    for k in 1..=48 {
        (a, b) = (2 * b - a, a - b);
        let expected = (1. / (std::f64::consts::SQRT_2 + 1.)).powi(k);
        for (coefficients, imaginary) in [([a, b, 0, -b], false), ([0, -b, -a, -b], true)] {
            let mut graph = Graph::default();
            graph
                .multiply_scalar(Cyclotomic8::new(coefficients, 0))
                .unwrap();
            let z = evaluate_complex(&graph, EvaluationLimits::default())
                .unwrap()
                .get(0, 0)
                .unwrap();
            let actual = if imaginary { -z.im } else { z.re };
            assert!(
                (actual / expected - 1.).abs() < 1e-13,
                "k={k}: {actual} vs {expected}"
            );
            assert_eq!(if imaginary { z.re } else { z.im }, 0.);
        }
    }
}

#[test]
fn integer_range_failure_uses_direct_conversion_only_without_severe_cancellation() {
    let mut graph = Graph::default();
    graph
        .multiply_scalar(Cyclotomic8::new([i128::MAX, -1, 0, 0], 0))
        .unwrap();
    let z = evaluate_complex(&graph, EvaluationLimits::default())
        .unwrap()
        .get(0, 0)
        .unwrap();
    assert_eq!(z.re, i128::MAX as f64);
    assert_eq!(z.im, -std::f64::consts::FRAC_1_SQRT_2);
    // k=b-d falls outside i128 and nearly cancels a*sqrt(2).
    let a = i128::MAX;
    let d = ((std::f64::consts::SQRT_2 - 1.) * a as f64) as i128;
    let mut graph = Graph::default();
    graph
        .multiply_scalar(Cyclotomic8::new([a, -a, 0, d], 0))
        .unwrap();
    assert_eq!(
        evaluate_complex(&graph, EvaluationLimits::default()),
        Err(Error::NumericalPrecisionLoss)
    );
}
