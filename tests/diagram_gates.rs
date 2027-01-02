// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{circuit::Gate, diagram::*, *};
#[path = "fixtures/qiskit_matrices.rs"]
mod fixtures;
fn builder(n: usize, limit: usize) -> DiagramBuilder {
    let space = EuclideanSpace::new(0);
    let site = space.standard_site().unwrap();
    DiagramBuilder::new(
        space,
        vec![site; n],
        DiagramLimits {
            max_vertices: limit,
        },
    )
    .unwrap()
}
fn append(b: &mut DiagramBuilder, g: &fixtures::ReferenceGate) -> Result<()> {
    let q = g.qubits;
    let a: Vec<_> = g
        .angles
        .iter()
        .map(|&(n, d)| RationalAngle::new(n, d))
        .collect::<Result<_>>()?;
    let z = |n, d| RationalPhase::new(n, d).unwrap();
    let angle = |n, d| RationalAngle::new(n, d).unwrap();
    let operation = match g.name {
        "id" => return Ok(()),
        "h" => Gate::H(q[0]).into(),
        "x" => Gate::XPhase {
            qubit: q[0],
            phase: z(1, 1),
        }
        .into(),
        "y" => Operation::Y(q[0]),
        "z" | "s" | "sdg" | "t" | "tdg" => Gate::ZPhase {
            qubit: q[0],
            phase: match g.name {
                "z" => z(1, 1),
                "s" => z(1, 2),
                "sdg" => z(-1, 2),
                "t" => z(1, 4),
                _ => z(-1, 4),
            },
        }
        .into(),
        "sx" | "sxdg" => Gate::XPhase {
            qubit: q[0],
            phase: if g.name == "sx" { z(1, 2) } else { z(-1, 2) },
        }
        .into(),
        "p" => Gate::ZPhase {
            qubit: q[0],
            phase: a[0].phase()?,
        }
        .into(),
        "rx" => Operation::Rx {
            qubit: q[0],
            angle: a[0],
        },
        "ry" => Operation::Ry {
            qubit: q[0],
            angle: a[0],
        },
        "rz" => Operation::Rz {
            qubit: q[0],
            angle: a[0],
        },
        "u2" => Operation::U3 {
            qubit: q[0],
            theta: angle(1, 2),
            phi: a[0],
            lambda: a[1],
        },
        "u3" => Operation::U3 {
            qubit: q[0],
            theta: a[0],
            phi: a[1],
            lambda: a[2],
        },
        "cx" => Gate::Cnot {
            control: q[0],
            target: q[1],
        }
        .into(),
        "cz" => Operation::Cz(q[0], q[1]),
        "swap" => Operation::Swap(q[0], q[1]),
        "cy" => Operation::ControlledU {
            control: q[0],
            target: q[1],
            theta: angle(1, 1),
            phi: angle(1, 2),
            lambda: angle(1, 2),
            gamma: RationalAngle::ZERO,
        },
        "ch" => Operation::ControlledU {
            control: q[0],
            target: q[1],
            theta: angle(1, 2),
            phi: RationalAngle::ZERO,
            lambda: angle(1, 1),
            gamma: RationalAngle::ZERO,
        },
        "csx" => {
            b.append(Gate::H(q[1]))?;
            b.append(Operation::ControlledPhase {
                controls: vec![q[0]],
                target: q[1],
                angle: angle(1, 2),
            })?;
            return b.append(Gate::H(q[1]));
        }
        "crx" => Operation::Crx {
            control: q[0],
            target: q[1],
            angle: a[0],
        },
        "cry" => Operation::Cry {
            control: q[0],
            target: q[1],
            angle: a[0],
        },
        "crz" => Operation::Crz {
            control: q[0],
            target: q[1],
            angle: a[0],
        },
        "cu" | "cu3" => Operation::ControlledU {
            control: q[0],
            target: q[1],
            theta: a[0],
            phi: a[1],
            lambda: a[2],
            gamma: if g.name == "cu" {
                a[3]
            } else {
                RationalAngle::ZERO
            },
        },
        "rxx" => Operation::Rxx {
            a: q[0],
            b: q[1],
            angle: a[0],
        },
        "rzz" => Operation::Rzz {
            a: q[0],
            b: q[1],
            angle: a[0],
        },
        "cswap" => Operation::ControlledSwap {
            control: q[0],
            a: q[1],
            b: q[2],
        },
        "mcx" => Operation::ControlledX {
            controls: q[..q.len() - 1].to_vec(),
            target: *q.last().unwrap(),
        },
        "mcp" => Operation::ControlledPhase {
            controls: q[..q.len() - 1].to_vec(),
            target: *q.last().unwrap(),
            angle: a[0],
        },
        _ => panic!("unmapped supplied gate {}", g.name),
    };
    b.append(operation)
}
#[test]
fn supplied_qiskit_reference_matrices_match_including_global_factors() {
    for reference in fixtures::REFERENCES {
        let mut b = builder(reference.qubits, 10000);
        for gate in reference.gates {
            append(&mut b, gate).unwrap();
        }
        let diagram = b.finish();
        diagram.unscaled_graph().validate().unwrap();
        let limits = EvaluationLimits {
            max_edges: 2048,
            max_work: 100_000_000,
            ..EvaluationLimits::default()
        };
        let matrix = diagram.evaluate_complex(limits).unwrap();
        assert_eq!(matrix.inputs(), reference.qubits);
        assert_eq!(matrix.outputs(), reference.qubits);
        for (col, expected) in reference.columns.iter().enumerate() {
            for row in 0..1 << reference.qubits {
                let actual = matrix.get(row, col).unwrap();
                assert!(
                    (actual.re - expected[2 * row]).abs() < 1e-10
                        && (actual.im - expected[2 * row + 1]).abs() < 1e-10,
                    "{} at ({row},{col}): {actual:?} versus ({},{})",
                    reference.name,
                    expected[2 * row],
                    expected[2 * row + 1]
                );
            }
        }
    }
}
#[test]
fn rotation_periods_and_non_clifford_global_factors_remain_exact() {
    let mut b = builder(1, 100);
    b.append(Operation::Rz {
        qubit: 0,
        angle: RationalAngle::new(1, 3).unwrap(),
    })
    .unwrap();
    assert_eq!(b.factor().phase, RationalPhase::new(-1, 6).unwrap());
    let d = b.finish();
    assert_eq!(d.to_graph(), Err(Error::UnsupportedPhase));
    let m = d.evaluate_complex(EvaluationLimits::default()).unwrap();
    assert!((m.get(0, 0).unwrap().re - (std::f64::consts::PI / 6.).cos()).abs() < 1e-12);
    let mut b = builder(1, 100);
    b.append(Operation::Rz {
        qubit: 0,
        angle: RationalAngle::new(2, 1).unwrap(),
    })
    .unwrap();
    let m = b.finish().evaluate(EvaluationLimits::default()).unwrap();
    assert_eq!(
        m.data(),
        &[
            Cyclotomic8::integer(-1),
            Cyclotomic8::ZERO,
            Cyclotomic8::ZERO,
            Cyclotomic8::integer(-1)
        ]
    );
}
#[test]
fn zero_preparation_and_projection_use_normalized_rectangular_maps() {
    let space = EuclideanSpace::new(0);
    let site = space.standard_site().unwrap();
    let mut b = builder(0, 100);
    assert_eq!(b.prepare_zero(site).unwrap(), 0);
    assert_eq!(b.qubits(), 1);
    let m = b
        .clone()
        .finish()
        .evaluate(EvaluationLimits::default())
        .unwrap();
    assert_eq!((m.inputs(), m.outputs()), (0, 1));
    assert_eq!(m.data(), &[Cyclotomic8::ONE, Cyclotomic8::ZERO]);
    b.project_zero(0).unwrap();
    assert_eq!(b.qubits(), 0);
    assert_eq!(
        b.finish()
            .evaluate(EvaluationLimits::default())
            .unwrap()
            .data(),
        &[Cyclotomic8::ONE]
    );
    let mut b = builder(2, 100);
    b.project_zero(0).unwrap();
    b.append(Gate::H(1)).unwrap();
    b.finish().unscaled_graph().validate().unwrap();
}
#[test]
fn vertex_limits_and_invalid_operands_leave_the_builder_unchanged() {
    let mut b = builder(2, 5);
    let before = b.clone();
    assert_eq!(
        b.append(Gate::Cnot {
            control: 0,
            target: 1
        }),
        Err(Error::ConstructionLimit(Some("max_vertices")))
    );
    assert_eq!(b, before);
    for operation in [
        Operation::Swap(0, 0),
        Operation::ControlledX {
            controls: vec![0, 0],
            target: 1,
        },
        Operation::Cz(0, 2),
        Operation::ProjectZero(2),
    ] {
        assert_eq!(b.append(operation), Err(Error::InvalidQubit));
        assert_eq!(b, before);
    }
    let mut b = builder(2, 6);
    b.append(Gate::Cnot {
        control: 0,
        target: 1,
    })
    .unwrap();
    assert_eq!(b.node_count(), 6);
}
#[test]
fn one_hundred_thousand_cnots_build_without_scalar_expansion() {
    let mut b = builder(2, 200004);
    for _ in 0..100000 {
        b.append(Gate::Cnot {
            control: 0,
            target: 1,
        })
        .unwrap();
    }
    assert_eq!(b.node_count(), 200004);
    assert_eq!(b.factor().sqrt2_power, 100000);
    assert_eq!(
        b.append(Gate::H(0)),
        Err(Error::ConstructionLimit(Some("max_vertices")))
    );
    let d = b.finish();
    assert_eq!(d.unscaled_graph().edge_count(), 300002);
    d.unscaled_graph().validate().unwrap();
}

#[test]
fn zero_and_many_control_cases_follow_the_basis_definition() {
    for controls in [0usize, 1, 4] {
        for phase_gate in [false, true] {
            let mut b = builder(controls + 1, 10000);
            let target = controls;
            let operation = if phase_gate {
                Operation::ControlledPhase {
                    controls: (0..controls).collect(),
                    target,
                    angle: RationalAngle::new(1, 3).unwrap(),
                }
            } else {
                Operation::ControlledX {
                    controls: (0..controls).collect(),
                    target,
                }
            };
            b.append(operation).unwrap();
            let d = b.finish();
            assert_eq!(d.output_qubits(), &(0..=controls).collect::<Vec<_>>());
            let m = d
                .evaluate_complex(EvaluationLimits {
                    max_edges: 2048,
                    max_work: 500_000_000,
                    ..EvaluationLimits::default()
                })
                .unwrap();
            for col in 0usize..1 << (controls + 1) {
                let enabled = col >> 1 == (1 << controls) - 1;
                let expected_row = if !phase_gate && enabled { col ^ 1 } else { col };
                for row in 0..1 << (controls + 1) {
                    let actual = m.get(row, col).unwrap();
                    let phase = if phase_gate && enabled && col & 1 == 1 {
                        std::f64::consts::PI / 3.
                    } else {
                        0.
                    };
                    let (re, im) = if row == expected_row {
                        (phase.cos(), phase.sin())
                    } else {
                        (0., 0.)
                    };
                    assert!(
                        (actual.re - re).abs() < 1e-9 && (actual.im - im).abs() < 1e-9,
                        "{controls} controls, phase={phase_gate}, ({row},{col}), {actual:?}"
                    );
                }
            }
        }
    }
    let mut b = builder(33, 5000);
    b.append(Operation::ControlledX {
        controls: (0..32).collect(),
        target: 32,
    })
    .unwrap();
    assert_eq!(b.qubits(), 33);
    b.finish().unscaled_graph().validate().unwrap();
}
#[test]
fn stable_wire_ids_survive_projection_and_clean_ancilla_allocation() {
    let space = EuclideanSpace::new(0);
    let site = space.standard_site().unwrap();
    let mut b = builder(2, 1000);
    b.project_zero(0).unwrap();
    assert_eq!(b.append(Gate::H(0)), Err(Error::InvalidQubit));
    b.append(Gate::H(1)).unwrap();
    let fresh = b.prepare_zero(site).unwrap();
    assert_eq!(fresh, 2);
    b.append(Gate::Cnot {
        control: 1,
        target: 2,
    })
    .unwrap();
    let d = b.finish();
    assert_eq!(d.output_qubits(), &[1, 2]);
    d.unscaled_graph().validate().unwrap();
}
#[test]
fn geometric_locality_unknown_sites_and_initial_limits_are_checked() {
    let mut space = EuclideanSpace::new(1);
    let a = space.add_site(Point::new(vec![0.]).unwrap()).unwrap();
    let b = space.add_site(Point::new(vec![0.]).unwrap()).unwrap();
    let mut builder =
        DiagramBuilder::new(space.clone(), vec![a, b], DiagramLimits::default()).unwrap();
    let before = builder.clone();
    assert_eq!(
        builder.append(Operation::Crx {
            control: 0,
            target: 1,
            angle: RationalAngle::new(1, 3).unwrap()
        }),
        Err(Error::NonLocalEdge)
    );
    assert_eq!(builder, before);
    let missing = space.add_site(Point::new(vec![1.]).unwrap()).unwrap();
    assert_eq!(builder.prepare_zero(missing), Err(Error::UnknownSite));
    assert_eq!(builder, before);
    assert!(matches!(
        DiagramBuilder::new(space, vec![a, b], DiagramLimits { max_vertices: 3 }),
        Err(Error::ConstructionLimit(Some("max_vertices")))
    ));
}

#[test]
fn projecting_a_prepared_one_is_zero_and_failed_ancilla_plans_are_atomic() {
    let space = EuclideanSpace::new(0);
    let site = space.standard_site().unwrap();
    let mut b = builder(0, 100);
    let q = b.prepare_zero(site).unwrap();
    b.append(Gate::XPhase {
        qubit: q,
        phase: RationalPhase::new(1, 1).unwrap(),
    })
    .unwrap();
    b.project_zero(q).unwrap();
    assert_eq!(
        b.finish()
            .evaluate(EvaluationLimits::default())
            .unwrap()
            .data(),
        &[Cyclotomic8::ZERO]
    );
    let mut b = builder(5, 14);
    let before = b.clone();
    assert_eq!(
        b.append(Operation::ControlledX {
            controls: vec![0, 1, 2, 3],
            target: 4
        }),
        Err(Error::ConstructionLimit(Some("max_vertices")))
    );
    assert_eq!(b, before);
}

#[test]
fn cz_uses_two_spiders_and_one_h_edge_at_the_exact_vertex_limit() {
    let mut b = builder(2, 6);
    b.append(Operation::Cz(0, 1)).unwrap();
    assert_eq!(b.node_count(), 6);
    assert_eq!(b.factor().sqrt2_power, 1);
    let diagram = b.finish();
    let graph = diagram.unscaled_graph();
    assert_eq!(graph.edge_count(), 5);
    assert_eq!(
        graph
            .edges()
            .filter(|(_, edge)| edge.kind == EdgeKind::Hadamard)
            .count(),
        1
    );
    let m = diagram.evaluate(EvaluationLimits::default()).unwrap();
    for row in 0..4 {
        for col in 0..4 {
            assert_eq!(
                m.get(row, col),
                Some(if row != col {
                    Cyclotomic8::ZERO
                } else if col == 3 {
                    Cyclotomic8::integer(-1)
                } else {
                    Cyclotomic8::ONE
                })
            );
        }
    }
    let mut b = builder(2, 5);
    let before = b.clone();
    assert_eq!(
        b.append(Operation::Cz(0, 1)),
        Err(Error::ConstructionLimit(Some("max_vertices")))
    );
    assert_eq!(b, before);
}
#[test]
fn swap_permutations_add_no_vertices_edges_or_scalars() {
    let mut b = builder(2, 4);
    b.append(Operation::Swap(0, 1)).unwrap();
    assert_eq!(b.node_count(), 4);
    assert_eq!(b.factor(), GlobalFactor::ONE);
    let diagram = b.finish();
    assert_eq!(diagram.unscaled_graph().edge_count(), 2);
    diagram.unscaled_graph().validate().unwrap();
    assert_eq!(diagram.output_qubits(), &[0, 1]);
    let m = diagram.evaluate(EvaluationLimits::default()).unwrap();
    for col in 0..4 {
        for row in 0..4 {
            assert_eq!(
                m.get(row, col),
                Some(if row == ((col & 1) << 1) | (col >> 1) {
                    Cyclotomic8::ONE
                } else {
                    Cyclotomic8::ZERO
                })
            );
        }
    }
}

#[test]
fn swapped_wires_preserve_later_gate_and_projection_operands() {
    let mut b = builder(3, 100);
    b.append(Gate::XPhase {
        qubit: 0,
        phase: RationalPhase::new(1, 1).unwrap(),
    })
    .unwrap();
    b.append(Operation::Swap(0, 2)).unwrap();
    b.append(Gate::Cnot {
        control: 0,
        target: 1,
    })
    .unwrap();
    b.append(Operation::Swap(1, 2)).unwrap();
    b.append(Gate::ZPhase {
        qubit: 0,
        phase: RationalPhase::new(1, 2).unwrap(),
    })
    .unwrap();
    let diagram = b.finish();
    diagram.unscaled_graph().validate().unwrap();
    let m = diagram.evaluate(EvaluationLimits::default()).unwrap();
    for col in 0..8 {
        let mut bits = [((col >> 2) & 1) ^ 1, (col >> 1) & 1, col & 1];
        bits.swap(0, 2);
        bits[1] ^= bits[0];
        bits.swap(1, 2);
        let output = 4 * bits[0] + 2 * bits[1] + bits[2];
        for row in 0..8 {
            assert_eq!(
                m.get(row, col),
                Some(if row != output {
                    Cyclotomic8::ZERO
                } else if bits[0] == 1 {
                    Cyclotomic8::omega(2)
                } else {
                    Cyclotomic8::ONE
                })
            );
        }
    }
    let space = EuclideanSpace::new(0);
    let site = space.standard_site().unwrap();
    let mut b = DiagramBuilder::new(space, vec![site; 2], DiagramLimits::default()).unwrap();
    b.append(Operation::Swap(0, 1)).unwrap();
    b.project_zero(0).unwrap();
    let fresh = b.prepare_zero(site).unwrap();
    assert_eq!(fresh, 2);
    b.append(Gate::Cnot {
        control: 1,
        target: fresh,
    })
    .unwrap();
    let diagram = b.finish();
    assert_eq!(diagram.output_qubits(), &[1, 2]);
    diagram.unscaled_graph().validate().unwrap();
    let m = diagram.evaluate(EvaluationLimits::default()).unwrap();
    for col in 0..4 {
        for row in 0..4 {
            assert_eq!(
                m.get(row, col),
                Some(if col & 1 == 0 && row == 3 * (col >> 1) {
                    Cyclotomic8::ONE
                } else {
                    Cyclotomic8::ZERO
                })
            );
        }
    }
}

#[test]
fn increasing_rz_denominators_do_not_require_one_common_phase_denominator() {
    let mut b = builder(1, 10000);
    let mut prefix = None;
    for n in 1..=1000 {
        b.append(Operation::Rz {
            qubit: 0,
            angle: RationalAngle::new(1, n).unwrap(),
        })
        .unwrap_or_else(|error| panic!("RZ(pi/{n}) failed: {error}"));
        if n == 100 {
            prefix = Some(b.clone().finish());
        }
    }
    assert!(b.node_count() <= 3002);
    assert_eq!(b.factor().sqrt2_power, 0);
    b.finish().unscaled_graph().validate().unwrap();
    let diagram = prefix.unwrap();
    diagram.unscaled_graph().validate().unwrap();
    let matrix = diagram
        .evaluate_complex(EvaluationLimits {
            max_edges: 10000,
            max_work: 10_000_000,
            ..EvaluationLimits::default()
        })
        .unwrap();
    // RZ(a) is diag(exp(-i*a/2),exp(i*a/2)); sum angles directly in f64.
    let half_angle = std::f64::consts::PI / 2. * (1..=100).map(|n| 1. / n as f64).sum::<f64>();
    for row in 0..2 {
        for col in 0..2 {
            let actual = matrix.get(row, col).unwrap();
            let (re, im) = if row != col {
                (0., 0.)
            } else {
                (
                    half_angle.cos(),
                    if row == 0 {
                        -half_angle.sin()
                    } else {
                        half_angle.sin()
                    },
                )
            };
            assert!(
                (actual.re - re).abs() < 1e-11,
                "{row},{col}: {actual:?} vs ({re},{im})"
            );
            assert!(
                (actual.im - im).abs() < 1e-11,
                "{row},{col}: {actual:?} vs ({re},{im})"
            );
        }
    }
}

#[test]
fn repeated_equal_rotation_angles_keep_the_compact_factor() {
    for denominator in [3, 7, 89] {
        let mut b = builder(1, 1002);
        for _ in 0..1000 {
            b.append(Operation::Rz {
                qubit: 0,
                angle: RationalAngle::new(1, denominator).unwrap(),
            })
            .unwrap();
        }
        assert_eq!(b.node_count(), 1002);
        assert_eq!(
            b.factor(),
            GlobalFactor {
                sqrt2_power: 0,
                phase: RationalPhase::new(-1000, 2 * denominator).unwrap()
            }
        );
        b.finish().unscaled_graph().validate().unwrap();
    }
}
