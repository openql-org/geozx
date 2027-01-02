// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::spectrum::*;
use geozx::*;
fn matrix(rows: usize, cols: usize, data: Vec<u8>) -> BinaryMatrix {
    BinaryMatrix::new(rows, cols, data, RankLimits::default()).unwrap()
}
fn css(rows: usize, cols: usize, data: Vec<u8>) -> CutState {
    CutState::css_state(matrix(rows, cols, data), RankLimits::default()).unwrap()
}
fn ghz(n: usize) -> CutState {
    css(1, n, vec![1; n])
}
fn placed(state: CutState, points: &[Vec<f64>]) -> PlacedState {
    let dimension = points.first().map_or(0, Vec::len);
    let mut space = EuclideanSpace::new(dimension);
    let mut sites = vec![];
    for p in points {
        let site = if dimension == 0 {
            space.standard_site().unwrap()
        } else {
            space.add_site(Point::new(p.clone()).unwrap()).unwrap()
        };
        sites.push(site);
    }
    PlacedState::new(state, space, sites).unwrap()
}
fn close(a: f64, b: f64, tolerance: f64) {
    assert!(
        (a - b).abs() <= tolerance,
        "{a} != {b} with tolerance {tolerance}"
    );
}
fn sides(n: usize, mask: usize) -> Vec<bool> {
    (0..n).map(|j| mask & (1 << j) != 0).collect()
}
#[test]
fn graph_and_css_cuts_retain_exact_schmidt_log_ranks() {
    let adjacency = matrix(4, 4, vec![0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0]);
    let state = CutState::graph_state(adjacency, RankLimits::default()).unwrap();
    assert_eq!(state.factors(), 4);
    assert_eq!(
        state.log2_cut_rank(&[true, true, false, false], RankLimits::default()),
        Ok(1)
    );
    assert_eq!(
        state.log2_cut_rank(&[true, false, true, false], RankLimits::default()),
        Ok(2)
    );
    for mask in 0..16 {
        let side = sides(4, mask);
        let complement: Vec<_> = side.iter().map(|b| !b).collect();
        assert_eq!(
            state.log2_cut_rank(&side, RankLimits::default()),
            state.log2_cut_rank(&complement, RankLimits::default())
        );
    }
    let repetition = ghz(4);
    for mask in 0..16 {
        assert_eq!(
            repetition.log2_cut_rank(&sides(4, mask), RankLimits::default()),
            Ok(if mask == 0 || mask == 15 { 0 } else { 1 })
        );
    }
    let product = css(0, 4, vec![]);
    assert_eq!(
        product.log2_cut_rank(&[true, false, true, false], RankLimits::default()),
        Ok(0)
    );
}
#[test]
fn invalid_state_families_and_cuts_are_rejected() {
    let l = RankLimits::default();
    assert!(matches!(
        CutState::graph_state(matrix(1, 2, vec![0, 0]), l),
        Err(Error::InvalidGraphState)
    ));
    assert!(matches!(
        CutState::graph_state(matrix(1, 1, vec![1]), l),
        Err(Error::InvalidGraphState)
    ));
    assert!(matches!(
        CutState::graph_state(matrix(2, 2, vec![0, 1, 0, 0]), l),
        Err(Error::InvalidGraphState)
    ));
    assert!(matches!(
        CutState::css_state(matrix(2, 2, vec![1, 1, 1, 1]), l),
        Err(Error::DependentGenerators)
    ));
    assert!(matches!(
        CutState::css_state(matrix(1, 1, vec![1]), RankLimits { max_work: 0, ..l }),
        Err(Error::RankLimit(Some("max_work")))
    ));
    assert!(matches!(
        CutState::graph_state(matrix(1, 1, vec![0]), RankLimits { max_work: 0, ..l }),
        Err(Error::RankLimit(Some("max_work")))
    ));
    assert_eq!(ghz(3).log2_cut_rank(&[true], l), Err(Error::InvalidCut));
    assert_eq!(
        ghz(3).log2_cut_rank(
            &[true, false, false],
            RankLimits {
                max_entries: 0,
                ..l
            }
        ),
        Err(Error::RankLimit(Some("max_entries")))
    );
}
#[test]
fn colocated_factors_and_projection_ties_cross_together() {
    let s = placed(ghz(3), &[vec![0.], vec![0.], vec![2.]]);
    assert_eq!(
        s.projection_integral(&[1.], SpectrumLimits::default()),
        Ok(2.)
    );
    assert_eq!(
        s.projection_integral(&[-2.], SpectrumLimits::default()),
        Ok(4.)
    );
    let same = placed(ghz(3), &[vec![1., 2.], vec![1., 2.], vec![1., 2.]]);
    assert_eq!(
        same.projection_integral(&[3., 4.], SpectrumLimits::default()),
        Ok(0.)
    );
    assert_eq!(same.sites().len(), same.state().factors());
    assert_ne!(same.sites()[0], same.sites()[1]);
    assert_eq!(same.space().dimension(), 2);
    let tied = placed(ghz(3), &[vec![0., 0.], vec![0., 1.], vec![2., 0.]]);
    assert_eq!(
        tied.projection_integral(&[1., 0.], SpectrumLimits::default()),
        Ok(2.)
    );
}
#[test]
fn required_geometric_benchmarks_match_their_functional_values() {
    let opts = SpectrumOptions::default();
    let zero = placed(ghz(3), &[vec![], vec![], vec![]])
        .estimate(opts)
        .unwrap();
    assert_eq!(zero.value, 0.);
    assert_eq!(zero.method, IntegrationMethod::ZeroDimensional);
    let line = placed(ghz(3), &[vec![0.], vec![1.], vec![2.]])
        .estimate(opts)
        .unwrap();
    assert_eq!(line.value, 2.);
    assert_eq!(line.method, IntegrationMethod::Line);
    let epr = placed(ghz(2), &[vec![0., 0.], vec![3., 4.]])
        .estimate(opts)
        .unwrap();
    close(epr.value, 5., 0.0001);
    let triangle = placed(
        ghz(3),
        &[vec![0., 0.], vec![1., 0.], vec![0.5, 3f64.sqrt() / 2.]],
    )
    .estimate(opts)
    .unwrap();
    close(triangle.value, 1.5, 0.0001);
    let square = vec![vec![0., 0.], vec![1., 0.], vec![1., 1.], vec![0., 1.]];
    let ghz_square = placed(ghz(4), &square).estimate(opts).unwrap();
    close(ghz_square.value, 2., 0.0001);
    let code = css(2, 4, vec![1, 1, 0, 0, 0, 1, 1, 1]);
    let code_square = placed(code, &square).estimate(opts).unwrap();
    close(code_square.value, 1. + 2f64.sqrt(), 0.0001);
    match code_square.method {
        IntegrationMethod::PlanarMidpoint {
            directions,
            refinement_difference,
        } => {
            assert_eq!(directions, 2 * opts.planar_directions);
            assert!(refinement_difference.is_finite() && refinement_difference >= 0.);
        }
        _ => panic!("expected planar method"),
    }
}
#[test]
fn translation_scaling_and_planar_embedding_have_the_expected_numeric_behavior() {
    let opts = SpectrumOptions::default();
    let s = placed(ghz(3), &[vec![-1., 0.], vec![0., 1.], vec![1., 0.]])
        .estimate(opts)
        .unwrap();
    let translated = placed(ghz(3), &[vec![6., -3.], vec![7., -2.], vec![8., -3.]])
        .estimate(opts)
        .unwrap();
    close(s.value, translated.value, 1e-10);
    let scaled = placed(ghz(3), &[vec![-3., 0.], vec![0., 3.], vec![3., 0.]])
        .estimate(opts)
        .unwrap();
    close(scaled.value, 3. * s.value, 1e-10);
    let planar_line = placed(ghz(3), &[vec![0., 0.], vec![1., 0.], vec![2., 0.]])
        .estimate(opts)
        .unwrap();
    close(planar_line.value, 2., 0.0001);
}
#[test]
fn gaussian_estimates_are_reproducible_and_report_statistical_uncertainty() {
    let points = vec![vec![0., 0., 0.], vec![1., 0., 0.]];
    let placed = placed(ghz(2), &points);
    let options = SpectrumOptions {
        gaussian_samples: 20_000,
        seed: 42,
        ..SpectrumOptions::default()
    };
    let a = placed.estimate(options).unwrap();
    let b = placed.estimate(options).unwrap();
    assert_eq!(a, b);
    match a.method {
        IntegrationMethod::GaussianMonteCarlo {
            seed,
            samples,
            sample_variance,
            standard_error,
        } => {
            assert_eq!(seed, 42);
            assert_eq!(samples, 20_000);
            assert!(sample_variance > 0.);
            assert!(standard_error > 0.);
            close(
                standard_error,
                (sample_variance / samples as f64).sqrt(),
                1e-14,
            );
            close(a.value, 1., 6. * standard_error);
        }
        _ => panic!("expected Gaussian method"),
    }
    let different = placed
        .estimate(SpectrumOptions {
            seed: 43,
            ..options
        })
        .unwrap();
    assert_ne!(a.value, different.value);
}
#[test]
fn empty_and_product_states_have_zero_geometric_functional() {
    let empty = CutState::graph_state(matrix(0, 0, vec![]), RankLimits::default()).unwrap();
    let empty = PlacedState::new(empty, EuclideanSpace::new(3), vec![]).unwrap();
    let estimate = empty.estimate(SpectrumOptions::default()).unwrap();
    assert_eq!(estimate.value, 0.);
    match estimate.method {
        IntegrationMethod::GaussianMonteCarlo {
            sample_variance,
            standard_error,
            ..
        } => {
            assert_eq!(sample_variance, 0.);
            assert_eq!(standard_error, 0.);
        }
        _ => panic!("expected Gaussian method"),
    }
    let product = placed(css(0, 3, vec![]), &[vec![-1.], vec![0.], vec![1.]]);
    assert_eq!(
        product.estimate(SpectrumOptions::default()).unwrap().value,
        0.
    );
}
#[test]
fn invalid_placements_directions_and_work_limits_are_explicit_errors() {
    assert!(matches!(
        PlacedState::new(ghz(2), EuclideanSpace::new(1), vec![]),
        Err(Error::ShapeMismatch)
    ));
    let mut zero = EuclideanSpace::new(0);
    let p = zero.standard_site().unwrap();
    assert!(matches!(
        PlacedState::new(ghz(2), EuclideanSpace::new(1), vec![p, p]),
        Err(Error::UnknownSite)
    ));
    assert_eq!(
        zero.add_site(Point::new(vec![]).unwrap()),
        Err(Error::ZeroDimensionalSite)
    );
    let s = placed(ghz(2), &[vec![0., 0.], vec![1., 0.]]);
    let l = SpectrumLimits::default();
    assert_eq!(
        s.projection_integral(&[1.], l),
        Err(Error::DimensionMismatch {
            expected: 2,
            actual: 1
        })
    );
    assert_eq!(
        s.projection_integral(&[f64::NAN, 0.], l),
        Err(Error::NonFiniteCoordinate)
    );
    assert_eq!(
        s.projection_integral(
            &[1., 0.],
            SpectrumLimits {
                max_factors: 1,
                ..l
            }
        ),
        Err(Error::SpectrumLimit(Some("max_factors")))
    );
    assert_eq!(
        s.projection_integral(
            &[1., 0.],
            SpectrumLimits {
                max_dimension: 1,
                ..l
            }
        ),
        Err(Error::SpectrumLimit(Some("max_dimension")))
    );
    assert_eq!(
        s.projection_integral(
            &[1., 0.],
            SpectrumLimits {
                max_directions: 0,
                ..l
            }
        ),
        Err(Error::SpectrumLimit(Some("max_directions")))
    );
    assert_eq!(
        s.projection_integral(
            &[1., 0.],
            SpectrumLimits {
                max_cut_evaluations: 0,
                ..l
            }
        ),
        Err(Error::SpectrumLimit(Some("max_cut_evaluations")))
    );
    assert_eq!(
        s.projection_integral(
            &[1., 0.],
            SpectrumLimits {
                rank: RankLimits {
                    max_entries: 0,
                    ..RankLimits::default()
                },
                ..l
            }
        ),
        Err(Error::RankLimit(Some("max_entries")))
    );
    assert_eq!(
        s.estimate(SpectrumOptions {
            planar_directions: 0,
            ..SpectrumOptions::default()
        }),
        Err(Error::InvalidIntegrationSettings)
    );
    assert_eq!(
        s.estimate(SpectrumOptions {
            planar_directions: usize::MAX,
            ..SpectrumOptions::default()
        }),
        Err(Error::SpectrumLimit(None))
    );
    assert_eq!(
        s.estimate(SpectrumOptions {
            planar_directions: usize::MAX / 2,
            ..SpectrumOptions::default()
        }),
        Err(Error::SpectrumLimit(None))
    );
    let three = placed(ghz(2), &[vec![0., 0., 0.], vec![1., 0., 0.]]);
    assert_eq!(
        three.estimate(SpectrumOptions {
            gaussian_samples: 1,
            ..SpectrumOptions::default()
        }),
        Err(Error::InvalidIntegrationSettings)
    );
}
#[test]
fn projection_and_estimator_numeric_overflow_are_not_hidden() {
    let l = SpectrumLimits::default();
    let s = placed(ghz(2), &[vec![-f64::MAX], vec![f64::MAX]]);
    assert_eq!(
        s.projection_integral(&[1.], l),
        Err(Error::GeometryOverflow)
    );
    let s = placed(ghz(2), &[vec![0.], vec![f64::MAX]]);
    assert_eq!(
        s.projection_integral(&[2.], l),
        Err(Error::GeometryOverflow)
    );
    let s = placed(ghz(2), &[vec![0., 0.], vec![0., f64::MAX]]);
    for count in [1, 2] {
        assert_eq!(
            s.estimate(SpectrumOptions {
                planar_directions: count,
                ..SpectrumOptions::default()
            }),
            Err(Error::GeometryOverflow)
        );
    }
    let s = placed(ghz(2), &[vec![0., 0., 0.], vec![1e200, 0., 0.]]);
    assert_eq!(
        s.estimate(SpectrumOptions {
            gaussian_samples: 10,
            ..SpectrumOptions::default()
        }),
        Err(Error::GeometryOverflow)
    );
}

#[test]
fn estimator_wide_budgets_are_checked_before_sampling() {
    let planar = placed(ghz(2), &[vec![0., 0.], vec![1., 0.]]);
    let options = SpectrumOptions {
        limits: SpectrumLimits {
            max_directions: 1,
            ..SpectrumLimits::default()
        },
        ..SpectrumOptions::default()
    };
    assert_eq!(
        planar.estimate(options),
        Err(Error::SpectrumLimit(Some("max_directions")))
    );
    let gaussian = placed(ghz(2), &[vec![0., 0., 0.], vec![1., 0., 0.]]);
    assert_eq!(
        gaussian.estimate(options),
        Err(Error::SpectrumLimit(Some("max_directions")))
    );
    let zero = placed(ghz(3), &[vec![], vec![], vec![]]);
    assert_eq!(
        zero.estimate(SpectrumOptions {
            limits: SpectrumLimits {
                max_factors: 1,
                ..SpectrumLimits::default()
            },
            ..SpectrumOptions::default()
        }),
        Err(Error::SpectrumLimit(Some("max_factors")))
    );
}

#[test]
fn gaussian_geometry_covers_axes_diagonals_and_multifactor_exact_values() {
    // EPR has F=distance in every dimension. GHZ3 on a triangle has
    // F=half its perimeter, also when that triangle is embedded in R^3.
    let cases = [
        (
            ghz(2),
            vec![vec![0., 0., 0., 0.], vec![1., -1., 1., -1.]],
            2.,
        ),
        (
            ghz(3),
            vec![
                vec![0., 0., 0., 0.],
                vec![1., 0., 0., 0.],
                vec![0., 0., 0., 1.],
            ],
            1. + 1. / 2f64.sqrt(),
        ),
        (ghz(2), vec![vec![0., 0., 0.], vec![1., 0., 0.]], 1.),
        (ghz(2), vec![vec![0., 0., 0.], vec![0., 1., 0.]], 1.),
        (ghz(2), vec![vec![0., 0., 0.], vec![0., 0., 1.]], 1.),
        (
            ghz(2),
            vec![vec![0., 0., 0.], vec![1., 1., 1.]],
            3f64.sqrt(),
        ),
        (
            ghz(2),
            vec![vec![0., 0., 0.], vec![1., -1., 0.]],
            2f64.sqrt(),
        ),
        (
            ghz(3),
            vec![vec![0., 0., 0.], vec![2., 0., 0.], vec![0., 3., 4.]],
            (7. + 29f64.sqrt()) / 2.,
        ),
        (
            ghz(4),
            vec![
                vec![0., 0., 0.],
                vec![1., -1., 1.],
                vec![2., -2., 2.],
                vec![3., -3., 3.],
            ],
            3. * 3f64.sqrt(),
        ),
        // Product of EPR pairs: the functional is additive, 5 + sqrt(3).
        (
            css(2, 4, vec![1, 1, 0, 0, 0, 0, 1, 1]),
            vec![
                vec![0., 0., 0.],
                vec![0., 3., 4.],
                vec![2., 2., 2.],
                vec![3., 1., 3.],
            ],
            5. + 3f64.sqrt(),
        ),
    ];
    for (state, points, expected) in cases {
        let estimate = placed(state, &points)
            .estimate(SpectrumOptions {
                gaussian_samples: 65536,
                seed: 20261231,
                limits: SpectrumLimits {
                    max_cut_evaluations: 262144,
                    ..SpectrumLimits::default()
                },
                ..SpectrumOptions::default()
            })
            .unwrap();
        close(estimate.value, expected, 0.012 * expected);
    }
}
#[test]
fn large_exact_translations_do_not_change_planar_projection_or_estimate() {
    let points = [vec![0., 0.], vec![3., 0.], vec![0., 4.]];
    let shifted: Vec<_> = points
        .iter()
        .map(|p| vec![p[0] + 1e15, p[1] - 1e15])
        .collect();
    let a = placed(ghz(3), &points);
    let b = placed(ghz(3), &shifted);
    for direction in [[0.3, 0.7], [-1.1, 2.3], [1., 0.]] {
        close(
            a.projection_integral(&direction, SpectrumLimits::default())
                .unwrap(),
            b.projection_integral(&direction, SpectrumLimits::default())
                .unwrap(),
            1e-12,
        );
    }
    let a = a.estimate(SpectrumOptions::default()).unwrap().value;
    let b = b.estimate(SpectrumOptions::default()).unwrap().value;
    close(a, 6., 0.0001);
    close(a, b, 1e-12);
}
#[test]
fn default_gaussian_budget_reaches_the_declared_factor_limit() {
    let n = SpectrumLimits::default().max_factors;
    let state = placed(css(0, n, vec![]), &vec![vec![0., 0., 0.]; n]);
    assert_eq!(
        state.estimate(SpectrumOptions::default()).unwrap().value,
        0.
    );
    let n = n + 1;
    let state = placed(css(0, n, vec![]), &vec![vec![0., 0., 0.]; n]);
    assert_eq!(
        state.estimate(SpectrumOptions::default()),
        Err(Error::SpectrumLimit(Some("max_factors")))
    );
}

#[test]
fn spectrum_resource_limits_are_inclusive_at_the_exact_boundary() {
    let state = placed(
        ghz(3),
        &[vec![0., 0., 0.], vec![1., 0., 0.], vec![2., 0., 0.]],
    );
    let limits = SpectrumLimits {
        max_factors: 3,
        max_dimension: 3,
        max_directions: 2,
        max_cut_evaluations: 4,
        ..SpectrumLimits::default()
    };
    assert!(
        state
            .estimate(SpectrumOptions {
                gaussian_samples: 2,
                limits,
                ..SpectrumOptions::default()
            })
            .is_ok()
    );
    assert_eq!(
        state.estimate(SpectrumOptions {
            gaussian_samples: 2,
            limits: SpectrumLimits {
                max_cut_evaluations: 3,
                ..limits
            },
            ..SpectrumOptions::default()
        }),
        Err(Error::SpectrumLimit(Some("max_cut_evaluations")))
    );
    assert_eq!(
        state.estimate(SpectrumOptions {
            gaussian_samples: 3,
            limits,
            ..SpectrumOptions::default()
        }),
        Err(Error::SpectrumLimit(Some("max_directions")))
    );
}

#[test]
fn centered_finite_projections_still_reject_an_overflowing_integral_sum() {
    let state = placed(ghz(3), &[vec![0.], vec![-f64::MAX], vec![f64::MAX]]);
    assert_eq!(
        state.projection_integral(&[1.], SpectrumLimits::default()),
        Err(Error::GeometryOverflow)
    );
}
