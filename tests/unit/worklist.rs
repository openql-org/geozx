// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::*;
use crate::{Cyclotomic8, EuclideanSpace, EvaluationLimits, NodeKind, Point, RationalPhase};

fn spider(graph: &mut Graph) -> NodeId {
    let site = graph.space().standard_site().unwrap();
    let zero = Some(RationalPhase::ZERO);
    graph.add_node(NodeKind::ZSpider, site, zero).unwrap()
}
/// Two spiders that can fuse, and the state after a faulty change instead of the fusion.
fn faulty(change: fn(&mut Graph, &RewriteMatch) -> Result<()>) -> (Run, Result<RewriteReport>) {
    let mut graph = Graph::default();
    let (a, b) = (spider(&mut graph), spider(&mut graph));
    graph.add_edge(a, b, EdgeKind::Plain).unwrap();
    let mut run = Run::new(&graph, &[RuleId::ZFusion], 1000).unwrap();
    let Search::Found(found) = run.first().unwrap() else {
        panic!("the spiders have a match");
    };
    let exact = Verification::Exact(EvaluationLimits::default());
    let report = run.step(&found, exact, change);
    (run, report)
}
#[test]
fn a_step_rejects_wrong_maps_and_undeclared_transports() {
    let (_, scaled) = faulty(|graph, _| graph.multiply_scalar(Cyclotomic8::integer(3)));
    assert_eq!(scaled, Err(Error::SemanticMismatch));
    let (_, transport) = faulty(|graph, found| {
        let node = found.nodes().next().unwrap();
        graph.add_edge(node, node, EdgeKind::Transport).map(|_| ())
    });
    assert_eq!(transport, Err(Error::RewriteInvariantViolation));
}
#[test]
fn the_final_check_finds_changes_far_from_the_match() {
    // The closed loop is the number 2, so the map is unchanged. The step rejects its
    // transport, and the check of the complete graph does so independently.
    let (run, report) = faulty(|graph, _| {
        let far = spider(graph);
        graph.add_edge(far, far, EdgeKind::Transport)?;
        graph.multiply_scalar(Cyclotomic8::new([1, 0, 0, 0], 1))
    });
    assert_eq!(report, Err(Error::RewriteInvariantViolation));
    assert_eq!(run.finish(), Err(Error::RewriteInvariantViolation));
    let run = Run::new(&Graph::default(), &[], 0).unwrap();
    assert_eq!(run.finish(), Ok(Graph::default()));
}
#[test]
fn accepted_steps_record_transports_with_and_without_matrices() {
    // A detour from 0 over 1 back to 0 through a spider with phase pi/4.
    let mut space = EuclideanSpace::new(1);
    let [origin, away] = [0., 1.].map(|x| space.add_site(Point::new(vec![x]).unwrap()).unwrap());
    let mut source = Graph::new(space);
    let quarter = Some(RationalPhase::new(1, 4).unwrap());
    let middle = source.add_node(NodeKind::ZSpider, away, quarter).unwrap();
    let ends = [0; 2].map(|_| {
        let end = source.add_node(NodeKind::Boundary, origin, None).unwrap();
        source.add_edge(middle, end, EdgeKind::Transport).unwrap();
        end
    });
    source.set_boundaries(vec![ends[0]], vec![ends[1]]).unwrap();
    for verification in [Verification::default(), Verification::NotRequested] {
        let mut graph = source.clone();
        let report = simplify(&mut graph, &RuleId::ALL, 10, verification).unwrap();
        let [step] = &report.steps[..] else {
            panic!("one relocation makes both edges local");
        };
        assert_eq!(
            (step.rule, report.stop),
            (RuleId::Relocate, StopReason::NoMatch)
        );
        assert_eq!((step.cost.removed.len(), step.cost.added.len()), (2, 0));
        assert_eq!(graph.node(middle).unwrap().site, origin);
    }
}
