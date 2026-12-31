// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::*;
#[test]
fn gaussian_uniforms_are_open_and_samples_repeat_for_the_same_seed() {
    let mut a = Gaussian::new(7);
    let mut b = Gaussian::new(7);
    for _ in 0..64 {
        let u = a.uniform();
        assert!(u > 0. && u < 1.);
        assert_eq!(u, b.uniform());
    }
    let mut a = Gaussian::new(17);
    let mut b = Gaussian::new(17);
    for _ in 0..64 {
        let x = a.next();
        assert!(x.is_finite());
        assert_eq!(x, b.next());
    }
}

#[test]
fn box_muller_pair_matches_splitmix64_reference_words() {
    // First two SplitMix64 output words for the all-zero initial state.
    let u = ((0xe220a8397b1dcdafu64 >> 12) as f64 + 0.5) / (1u64 << 52) as f64;
    let v = ((0x6e789e6aa1b965f4u64 >> 12) as f64 + 0.5) / (1u64 << 52) as f64;
    let radius = (-2. * u.ln()).sqrt();
    let angle = 2. * std::f64::consts::PI * v;
    let mut random = Gaussian::new(0);
    assert!((random.next() - radius * angle.cos()).abs() < 1e-14);
    assert!((random.next() - radius * angle.sin()).abs() < 1e-14);
}
#[test]
fn gaussian_components_have_identity_covariance() {
    let mut random = Gaussian::new(20261231);
    let count = 50000;
    let mut sums = [0.; 3];
    let mut moments = [[0.; 3]; 3];
    for _ in 0..count {
        let x = [random.next(), random.next(), random.next()];
        for i in 0..3 {
            sums[i] += x[i];
            for j in 0..3 {
                moments[i][j] += x[i] * x[j];
            }
        }
    }
    for i in 0..3 {
        assert!((sums[i] / count as f64).abs() < 0.02);
        for j in 0..3 {
            let covariance =
                moments[i][j] / count as f64 - sums[i] * sums[j] / (count as f64).powi(2);
            assert!((covariance - if i == j { 1. } else { 0. }).abs() < 0.03);
        }
    }
}
#[test]
fn two_sample_mean_and_unbiased_variance_follow_the_definitions() {
    let mut space = EuclideanSpace::new(3);
    let a = space
        .add_site(crate::Point::new(vec![0., 0., 0.]).unwrap())
        .unwrap();
    let b = space
        .add_site(crate::Point::new(vec![1., 0., 0.]).unwrap())
        .unwrap();
    let rank = RankLimits::default();
    let matrix = BinaryMatrix::new(1, 2, vec![1, 1], rank).unwrap();
    let state = CutState::css_state(matrix, rank).unwrap();
    let state = PlacedState::new(state, space, vec![a, b]).unwrap();
    let mut random = Gaussian::new(7);
    let x = random.next();
    random.next();
    random.next();
    let y = random.next();
    let values = [
        x.abs() * (std::f64::consts::PI / 2.).sqrt(),
        y.abs() * (std::f64::consts::PI / 2.).sqrt(),
    ];
    let expected_mean = (values[0] + values[1]) / 2.;
    // For exactly two samples, sum squared deviations divided by n-1 is (a-b)^2/2.
    let expected_variance = (values[0] - values[1]).powi(2) / 2.;
    let estimate = state
        .estimate(SpectrumOptions {
            seed: 7,
            gaussian_samples: 2,
            ..SpectrumOptions::default()
        })
        .unwrap();
    assert!((estimate.value - expected_mean).abs() < 1e-14);
    match estimate.method {
        IntegrationMethod::GaussianMonteCarlo {
            sample_variance,
            standard_error,
            ..
        } => {
            assert!((sample_variance - expected_variance).abs() < 1e-14);
            assert!((standard_error - (expected_variance / 2.).sqrt()).abs() < 1e-14);
        }
        _ => panic!("expected Gaussian integration"),
    }
}
