// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::*;
#[path = "common/circuits.rs"]
mod circuits;
#[test]
fn elimination_matches_reference_on_small_loopy_multigraphs() {
    let limits = EvaluationLimits::default();
    for ka in [NodeKind::ZSpider, NodeKind::XSpider] {
        for kb in [NodeKind::ZSpider, NodeKind::XSpider] {
            for mask in 0usize..64 {
                let mut g = Graph::default();
                let p = g.space().standard_site().unwrap();
                let a = g
                    .add_node(ka, p, Some(RationalPhase::new(1, 4).unwrap()))
                    .unwrap();
                let b = g
                    .add_node(kb, p, Some(RationalPhase::new(1, 1).unwrap()))
                    .unwrap();
                for (j, [u, v]) in [[a, a], [b, b], [a, b]].into_iter().enumerate() {
                    let k = (mask >> (2 * j)) & 3;
                    if k != 0 {
                        g.add_edge(
                            u,
                            v,
                            match k {
                                1 => EdgeKind::Plain,
                                2 => EdgeKind::Hadamard,
                                _ => EdgeKind::Transport,
                            },
                        )
                        .unwrap();
                    }
                }
                assert_eq!(
                    evaluate(&g, limits),
                    evaluate_reference(&g, limits),
                    "case {mask} {ka:?} {kb:?}"
                );
            }
        }
    }
}
#[test]
fn toffoli_squared_is_exact_identity_at_a_configured_edge_budget() {
    let g = circuits::toffoli();
    let squared = g.compose(&g).unwrap();
    let limits = EvaluationLimits {
        max_edges: 256,
        ..EvaluationLimits::default()
    };
    assert_eq!(
        evaluate(&squared, limits).unwrap(),
        evaluate(&circuits::identity(3), limits).unwrap()
    );
    assert_eq!(
        evaluate(&squared, EvaluationLimits::default()),
        Err(Error::EvaluationLimit(Some("max_edges")))
    );
}
#[test]
fn both_evaluators_reject_unsupported_phases_and_invalid_inputs() {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    g.add_node(
        NodeKind::ZSpider,
        p,
        Some(RationalPhase::new(1, 3).unwrap()),
    )
    .unwrap();
    g.multiply_scalar(Cyclotomic8::ZERO).unwrap();
    for eval in [evaluate, evaluate_reference] {
        assert_eq!(
            eval(&g, EvaluationLimits::default()),
            Err(Error::UnsupportedPhase)
        );
    }
    let mut g = Graph::default();
    g.add_node(NodeKind::Identity, p, None).unwrap();
    assert_eq!(
        evaluate(&g, EvaluationLimits::default()),
        Err(Error::InvalidArity {
            expected: 2,
            actual: 0
        })
    );
    assert_eq!(
        evaluate_reference(&g, EvaluationLimits::default()),
        Err(Error::InvalidArity {
            expected: 2,
            actual: 0
        })
    );
}
#[test]
fn intermediate_factor_and_reference_enumeration_limits_remain_enforced() {
    let mut g = Graph::default();
    let p = g.space().standard_site().unwrap();
    let x = g
        .add_node(NodeKind::XSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    for _ in 0..4 {
        let h = g.add_node(NodeKind::Hadamard, p, None).unwrap();
        g.add_edge(x, h, EdgeKind::Plain).unwrap();
        g.add_edge(h, x, EdgeKind::Hadamard).unwrap();
    }
    assert_eq!(
        evaluate(
            &g,
            EvaluationLimits {
                max_entries: 1,
                ..EvaluationLimits::default()
            }
        ),
        Err(Error::EvaluationLimit(Some("max_entries")))
    );
    for (l, name) in [
        (
            EvaluationLimits {
                max_edges: 0,
                ..EvaluationLimits::default()
            },
            "max_edges",
        ),
        (
            EvaluationLimits {
                max_entries: 0,
                ..EvaluationLimits::default()
            },
            "max_entries",
        ),
        (
            EvaluationLimits {
                max_work: 0,
                ..EvaluationLimits::default()
            },
            "max_work",
        ),
    ] {
        assert_eq!(
            evaluate_reference(&g, l),
            Err(Error::EvaluationLimit(Some(name)))
        );
    }
}

#[test]
fn evaluation_edge_and_output_entry_limits_include_the_exact_boundary() {
    let g = circuits::identity(1);
    let limits = EvaluationLimits {
        max_edges: 1,
        max_entries: 4,
        ..EvaluationLimits::default()
    };
    for evaluate in [evaluate, evaluate_reference] {
        assert!(evaluate(&g, limits).is_ok());
        assert_eq!(
            evaluate(
                &g,
                EvaluationLimits {
                    max_edges: 0,
                    ..limits
                }
            ),
            Err(Error::EvaluationLimit(Some("max_edges")))
        );
        assert_eq!(
            evaluate(
                &g,
                EvaluationLimits {
                    max_entries: 3,
                    ..limits
                }
            ),
            Err(Error::EvaluationLimit(Some("max_entries")))
        );
    }
    // Empty graph charges one planning unit and one output-entry unit.
    assert!(
        evaluate(
            &Graph::default(),
            EvaluationLimits {
                max_work: 2,
                max_entries: 1,
                max_edges: 0
            }
        )
        .is_ok()
    );
    assert_eq!(
        evaluate(
            &Graph::default(),
            EvaluationLimits {
                max_work: 1,
                max_entries: 1,
                max_edges: 0
            }
        ),
        Err(Error::EvaluationLimit(Some("max_work")))
    );
}
