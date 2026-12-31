// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use geozx::{
    circuit::{Circuit, Gate},
    rewrite::{RuleId, Verification, simplify},
    *,
};
fn space() -> (EuclideanSpace, Vec<SiteId>) {
    let mut space = EuclideanSpace::new(2);
    let sites = [[0., 0.], [0., 3.], [4., 0.], [0., 0.]]
        .into_iter()
        .map(|x| space.add_site(Point::new(x.to_vec()).unwrap()).unwrap())
        .collect();
    (space, sites)
}
#[test]
fn remote_cnot_round_trip_retains_exact_semantics_and_cost() {
    let (space, p) = space();
    let mut c = Circuit::new(space.clone(), vec![p[0], p[1]]).unwrap();
    c.move_qubit(1, p[0]).unwrap();
    assert_eq!(c.sites(), &[p[0], p[0]]);
    c.append(Gate::Cnot {
        control: 0,
        target: 1,
    })
    .unwrap();
    c.move_qubit(1, p[1]).unwrap();
    assert_eq!(c.sites(), &[p[0], p[1]]);
    let g = c.into_graph();
    g.validate().unwrap();
    assert_eq!(
        wire_cost(&g).unwrap(),
        WireCost {
            value: 6.,
            transport_count: 2
        }
    );
    for (id, site) in g.inputs().iter().zip([p[0], p[1]]) {
        assert_eq!(g.node(*id).unwrap().site, site);
    }
    for (id, site) in g.outputs().iter().zip([p[0], p[1]]) {
        assert_eq!(g.node(*id).unwrap().site, site);
    }
    let m = evaluate(&g, EvaluationLimits::default()).unwrap();
    for column in 0..4 {
        let expected = if column & 2 != 0 { column ^ 1 } else { column };
        for row in 0..4 {
            assert_eq!(
                m.get(row, column),
                Some(if row == expected {
                    Cyclotomic8::ONE
                } else {
                    Cyclotomic8::ZERO
                })
            );
        }
    }
    assert_eq!(
        wire_cost(&g.adjoint().unwrap()).unwrap(),
        wire_cost(&g).unwrap()
    );
}
#[test]
fn transport_path_simplifies_with_certificate_and_fixed_boundaries() {
    let (space, p) = space();
    let mut c = Circuit::new(space, vec![p[0]]).unwrap();
    c.move_qubit(0, p[1]).unwrap();
    c.move_qubit(0, p[2]).unwrap();
    let mut g = c.into_graph();
    let before = evaluate(&g, EvaluationLimits::default()).unwrap();
    assert_eq!(wire_cost(&g).unwrap().value, 8.);
    let inputs = g.inputs().to_vec();
    let outputs = g.outputs().to_vec();
    let report = simplify(&mut g, &RuleId::ALL, 64, Verification::default()).unwrap();
    assert!(
        report
            .steps
            .iter()
            .any(|s| s.rule == RuleId::TransportDirect)
    );
    assert_eq!(
        wire_cost(&g).unwrap(),
        WireCost {
            value: 4.,
            transport_count: 1
        }
    );
    assert_eq!(evaluate(&g, EvaluationLimits::default()).unwrap(), before);
    assert_eq!(g.inputs(), inputs);
    assert_eq!(g.outputs(), outputs);
}
#[test]
fn explicit_zero_length_moves_are_retained_and_invalid_moves_are_atomic() {
    let (space, p) = space();
    let mut c = Circuit::new(space.clone(), vec![p[0], p[1]]).unwrap();
    for destination in [p[0], p[3]] {
        c.move_qubit(0, destination).unwrap();
    }
    assert_eq!(c.sites(), &[p[3], p[1]]);
    assert_eq!(
        wire_cost(c.graph()).unwrap(),
        WireCost {
            value: 0.,
            transport_count: 2
        }
    );
    assert_eq!(
        c.append(Gate::Cnot {
            control: 0,
            target: 1
        }),
        Err(Error::NonLocalEdge)
    );
    let original = c.clone();
    assert_eq!(c.move_qubit(2, p[0]), Err(Error::InvalidQubit));
    assert_eq!(c, original);
    let mut extra = space.clone();
    let missing = extra.add_site(Point::new(vec![1., 1.]).unwrap()).unwrap();
    assert_eq!(c.move_qubit(0, missing), Err(Error::UnknownSite));
    assert_eq!(c, original);
    let mut empty = Circuit::new(space, vec![]).unwrap();
    assert_eq!(empty.move_qubit(0, p[0]), Err(Error::InvalidQubit));
}

#[test]
fn appending_gates_preserves_boundaries_and_spectator_incidence_ids() {
    let (space, p) = space();
    let mut c = Circuit::new(space, vec![p[0], p[0], p[1]]).unwrap();
    let inputs = c.graph().inputs().to_vec();
    let outputs = c.graph().outputs().to_vec();
    let spectator = c.graph().ports(outputs[2]).unwrap();
    for gate in [
        Gate::H(0),
        Gate::ZPhase {
            qubit: 1,
            phase: RationalPhase::new(1, 4).unwrap(),
        },
        Gate::Cnot {
            control: 0,
            target: 1,
        },
    ] {
        c.append(gate).unwrap();
        c.graph().validate().unwrap();
        assert_eq!(c.graph().inputs(), inputs);
        assert_eq!(c.graph().outputs(), outputs);
        assert_eq!(c.graph().ports(outputs[2]).unwrap(), spectator);
    }
    c.move_qubit(0, p[1]).unwrap();
    c.append(Gate::H(0)).unwrap();
    c.move_qubit(0, p[0]).unwrap();
    c.append(Gate::Cnot {
        control: 0,
        target: 1,
    })
    .unwrap();
    c.graph().validate().unwrap();
}
