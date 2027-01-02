// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{
    geometry::*,
    rewrite::{SemanticVerification, StopReason, Verification, extension::*},
    *,
};
struct Metric(f64);
impl TransportMetric for Metric {
    fn distance(&self, _: &EuclideanSpace, _: SiteId, _: SiteId) -> Result<f64> {
        Ok(self.0)
    }
}
#[test]
fn custom_transport_metrics_and_outward_bounds_have_separate_contracts() {
    let mut s = EuclideanSpace::new(2);
    let a = s.add_site(Point::new(vec![0., 0.]).unwrap()).unwrap();
    let b = s.add_site(Point::new(vec![3., 4.]).unwrap()).unwrap();
    let same = s.add_site(Point::new(vec![0., 0.]).unwrap()).unwrap();
    let bounds = distance_bounds(&s, a, b).unwrap();
    assert!(bounds.lower <= 5. && bounds.upper >= 5.);
    assert_eq!(
        distance_bounds(&s, a, same).unwrap(),
        CostInterval {
            lower: 0.,
            upper: 0.
        }
    );
    let mut g = Graph::new(s);
    let i = g.add_node(NodeKind::Boundary, a, None).unwrap();
    let o = g.add_node(NodeKind::Boundary, b, None).unwrap();
    g.add_edge(i, o, EdgeKind::Transport).unwrap();
    g.set_boundaries(vec![i], vec![o]).unwrap();
    assert_eq!(wire_cost_with(&g, &Metric(7.)).unwrap().value, 7.);
    for value in [-1., f64::INFINITY, f64::NAN] {
        assert_eq!(
            wire_cost_with(&g, &Metric(value)),
            Err(Error::GeometryOverflow)
        );
    }
    let bounds = wire_cost_bounds(&g).unwrap();
    assert!(bounds.lower <= 5. && bounds.upper >= 5.);
    let mut huge = EuclideanSpace::new(1);
    let a = huge.add_site(Point::new(vec![f64::MAX]).unwrap()).unwrap();
    let b = huge.add_site(Point::new(vec![-f64::MAX]).unwrap()).unwrap();
    assert_eq!(distance_bounds(&huge, a, b), Err(Error::GeometryOverflow));
}
struct Rule {
    node: NodeId,
    kind: u8,
}
impl CustomRule for Rule {
    fn name(&self) -> &str {
        "test-rule"
    }
    fn propose(&self, g: &Graph) -> Result<Option<Graph>> {
        if self.kind == 0 {
            return Ok(None);
        }
        let mut copy = g.clone();
        match self.kind {
            1 => {}
            2 => copy.set_phase(self.node, RationalPhase::new(1, 1)?)?,
            3 => {
                copy.add_node(
                    NodeKind::ZSpider,
                    copy.node(self.node)?.site,
                    Some(RationalPhase::ZERO),
                )?;
                copy.multiply_scalar(Cyclotomic8::new([1, 0, 0, 0], 1))?;
            }
            4 => {
                copy.set_boundaries(copy.outputs().to_vec(), copy.inputs().to_vec())?;
            }
            _ => return Err(Error::ConstructionLimit(None)),
        }
        Ok(Some(copy))
    }
}
#[test]
fn external_rules_use_atomic_validation_and_exact_semantic_verification() {
    let mut graph = Graph::default();
    let p = graph.space().standard_site().unwrap();
    let z = graph
        .add_node(NodeKind::ZSpider, p, Some(RationalPhase::ZERO))
        .unwrap();
    let b = graph.add_node(NodeKind::Boundary, p, None).unwrap();
    graph.add_edge(z, b, EdgeKind::Plain).unwrap();
    graph.set_boundaries(vec![], vec![b]).unwrap();
    let source = graph.clone();
    for kind in [0, 1] {
        assert!(
            apply_custom(&mut graph, &Rule { node: z, kind }, Verification::default())
                .unwrap()
                .is_none()
        );
    }
    assert_eq!(
        apply_custom(
            &mut graph,
            &Rule { node: z, kind: 2 },
            Verification::default()
        ),
        Err(Error::SemanticMismatch)
    );
    assert_eq!(graph, source);
    assert_eq!(
        apply_custom(
            &mut graph,
            &Rule { node: z, kind: 4 },
            Verification::default()
        ),
        Err(Error::RewriteInvariantViolation)
    );
    assert_eq!(
        apply_custom(
            &mut graph,
            &Rule { node: z, kind: 5 },
            Verification::default()
        ),
        Err(Error::ConstructionLimit(None))
    );
    let report = apply_custom(
        &mut graph,
        &Rule { node: z, kind: 3 },
        Verification::default(),
    )
    .unwrap()
    .unwrap();
    assert_eq!(report.semantics, SemanticVerification::Exact);
    assert_eq!(report.rule, "test-rule");
    assert_eq!(
        evaluate(&graph, Default::default()).unwrap(),
        evaluate(&source, Default::default()).unwrap()
    );
    let mut candidate = source.clone();
    let rule = Rule { node: z, kind: 3 };
    assert_eq!(
        simplify_custom(&mut candidate, &[&rule], 0, Verification::default())
            .unwrap()
            .stop,
        StopReason::StepLimit
    );
    assert_eq!(candidate, source);
    let report = simplify_custom(&mut candidate, &[&rule], 2, Verification::NotRequested).unwrap();
    assert_eq!(report.steps.len(), 2);
    assert_eq!(
        report.steps[0].semantics,
        SemanticVerification::NotRequested
    );
    assert_eq!(
        simplify_custom(&mut candidate, &[], 2, Verification::default())
            .unwrap()
            .stop,
        StopReason::NoMatch
    );
    let mut candidate = source.clone();
    let error = Rule { node: z, kind: 5 };
    assert_eq!(
        simplify_custom(&mut candidate, &[&error], 1, Verification::default()),
        Err(Error::ConstructionLimit(None))
    );
    assert_eq!(candidate, source);
}

#[test]
fn interval_addition_rejects_invalid_or_unrepresentable_cost_ranges() {
    let max = CostInterval {
        lower: f64::MAX,
        upper: f64::MAX,
    };
    assert_eq!(max.checked_add(max), Err(Error::GeometryOverflow));
    let zero = CostInterval {
        lower: 0.,
        upper: 0.,
    };
    for invalid in [
        CostInterval {
            lower: -1.,
            upper: 0.,
        },
        CostInterval {
            lower: 2.,
            upper: 1.,
        },
        CostInterval {
            lower: 0.,
            upper: f64::NAN,
        },
    ] {
        assert_eq!(zero.checked_add(invalid), Err(Error::GeometryOverflow));
    }
}

#[test]
fn no_op_external_rules_do_not_block_later_proposals() {
    let mut graph = Graph::default();
    let site = graph.space().standard_site().unwrap();
    let z = graph
        .add_node(NodeKind::ZSpider, site, Some(RationalPhase::ZERO))
        .unwrap();
    let none = Rule { node: z, kind: 0 };
    let append = Rule { node: z, kind: 3 };
    let result =
        simplify_custom(&mut graph, &[&none, &append], 1, Verification::default()).unwrap();
    assert_eq!(result.steps.len(), 1);
    assert_eq!(result.stop, StopReason::StepLimit);
}
