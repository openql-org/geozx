// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use super::*;
fn builder() -> DiagramBuilder {
    let space = EuclideanSpace::new(0);
    let site = space.standard_site().unwrap();
    DiagramBuilder::new(space, vec![site; 2], DiagramLimits::default()).unwrap()
}
#[test]
fn patch_overlays_retain_edits_for_old_and_new_records_and_retired_wires() {
    let b = builder();
    let before = b.clone();
    let mut plan = Planner::new(&b, DiagramLimits::default());
    let original = plan.wire(0).unwrap();
    plan.gate(Gate::H(0)).unwrap();
    let current = plan.wire(0).unwrap();
    let inserted = plan.patch.nodes[0].0;
    assert_eq!(
        plan.edge_mut(original.port.edge).unwrap().endpoints[original.port.end],
        inserted
    );
    assert_eq!(
        plan.edge_mut(current.port.edge).unwrap().endpoints[1],
        original.output
    );
    let layout = crate::LayoutPoint::new(2., 3.).unwrap();
    plan.node_mut(original.output).unwrap().layout = Some(layout);
    assert_eq!(plan.node_mut(original.output).unwrap().layout, Some(layout));
    let site = original.site;
    let fresh = plan.prepare(site).unwrap();
    let output = plan.wire(fresh).unwrap().output;
    assert_eq!(plan.node_mut(output).unwrap().kind, NodeKind::Boundary);
    plan.project(fresh).unwrap();
    assert_eq!(plan.wire(fresh), Err(Error::InvalidQubit));
    assert_eq!(plan.wire(100), Err(Error::InvalidQubit));
    assert_eq!(b, before);
}
#[test]
fn scalar_preflight_failures_do_not_commit_a_completed_patch() {
    let mut b = builder();
    b.factor.sqrt2_power = i128::MAX;
    let before = b.clone();
    assert_eq!(
        b.append(Gate::Cnot {
            control: 0,
            target: 1
        }),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(b, before);
    let d = i128::MAX / 2;
    let mut b = builder();
    b.factor.phase = P::new(1, d).unwrap();
    b.limits.max_vertices = 6;
    let before = b.clone();
    assert_eq!(
        b.append(Operation::Rz {
            qubit: 0,
            angle: A::new(2, d - 1).unwrap()
        }),
        Err(Error::ConstructionLimit(Some("max_vertices")))
    );
    assert_eq!(b, before);
    let mut b = builder();
    b.next_qubit = usize::MAX;
    let before = b.clone();
    assert_eq!(
        b.prepare_zero(b.wires[&0].site),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(b, before);
}

#[test]
fn retained_phase_components_are_exact_unit_scalars_in_both_evaluators() {
    let b = builder();
    let site = b.wires[&0].site;
    for k in 0..8 {
        let empty =
            DiagramBuilder::new(b.graph.space().clone(), vec![], DiagramLimits::default()).unwrap();
        let mut planner = Planner::new(&empty, DiagramLimits::default());
        planner.retain_phase(site, P::new(k, 4).unwrap()).unwrap();
        assert_eq!(planner.factor, GlobalFactor::ONE);
        assert_eq!(planner.patch.nodes.len(), 2);
        assert_eq!(planner.patch.edges.len(), 2);
        let mut graph = empty.graph.clone();
        graph.commit_diagram_patch(planner.patch);
        graph.validate().unwrap();
        let expected = &[crate::Cyclotomic8::omega(k as u8)];
        assert_eq!(
            crate::evaluate(&graph, crate::EvaluationLimits::default())
                .unwrap()
                .data(),
            expected
        );
        assert_eq!(
            crate::evaluate_reference(&graph, crate::EvaluationLimits::default())
                .unwrap()
                .data(),
            expected
        );
    }
}
#[test]
fn full_factor_exponent_limits_remain_checked_and_atomic() {
    for operation in [
        Operation::PrepareZero(builder().wires[&0].site),
        Operation::ProjectZero(0),
    ] {
        let mut b = builder();
        b.factor.sqrt2_power = i128::MIN;
        let before = b.clone();
        assert_eq!(b.append(operation), Err(Error::ArithmeticOverflow));
        assert_eq!(b, before);
    }
    let mut b = builder();
    b.factor.sqrt2_power = i128::MAX;
    let before = b.clone();
    assert_eq!(
        b.append(Operation::Cz(0, 1)),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(b, before);
}
