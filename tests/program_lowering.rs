// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{
    circuit::Gate,
    diagram::{DiagramLimits, Operation},
    program::{Program, ProgramLimits},
    qasm::*,
    rewrite::Verification,
    *,
};
#[path = "fixtures/qiskit_matrices.rs"]
mod fixtures;
const HEADER: &str = "OPENQASM 2.0; include \"qelib1.inc\";";
#[test]
fn all_supplied_matrices_match_lowered_programs_including_global_phase() {
    for reference in fixtures::REFERENCES {
        let mut source = format!("{HEADER} qreg q[{}];", reference.qubits);
        for gate in reference.gates {
            source.push_str(gate.name);
            if !gate.angles.is_empty() {
                source.push('(');
                source.push_str(
                    &gate
                        .angles
                        .iter()
                        .map(|(n, d)| format!("{n}*pi/{d}"))
                        .collect::<Vec<_>>()
                        .join(","),
                );
                source.push(')');
            }
            source.push(' ');
            source.push_str(
                &gate
                    .qubits
                    .iter()
                    .map(|q| format!("q[{q}]"))
                    .collect::<Vec<_>>()
                    .join(","),
            );
            source.push(';');
        }
        let diagram = read_qasm2(&source, QasmLimits::default())
            .unwrap_or_else(|error| panic!("{}: {error}", reference.name));
        let diagram = diagram.to_diagram(DiagramLimits::default()).unwrap();
        diagram.unscaled_graph().validate().unwrap();
        let matrix = diagram
            .evaluate_complex(EvaluationLimits {
                max_edges: 4096,
                max_entries: 1 << 16,
                max_work: 100_000_000,
            })
            .unwrap();
        for (col, expected) in reference.columns.iter().enumerate() {
            for row in 0..1 << reference.qubits {
                let actual = matrix.get(row, col).unwrap();
                assert!(
                    (actual.re - expected[2 * row]).abs() < 1e-11
                        && (actual.im - expected[2 * row + 1]).abs() < 1e-11,
                    "{} ({row},{col}): {actual:?}",
                    reference.name
                );
            }
        }
    }
}

#[test]
fn general_qasm_optimizes_and_routes_with_its_exact_global_multiplier() {
    let source =
        format!("{HEADER} qreg q[3]; rz(pi/3) q[0]; y q[1]; ccx q[0],q[1],q[2]; ry(pi/4) q[2];");
    let program = read_qasm2(&source, QasmLimits::default()).unwrap();
    assert_eq!(program.factor().phase, RationalPhase::new(5, 24).unwrap());
    let optimized = geozx::phase_gadget::optimize_phase_blocks(
        &program,
        geozx::phase_gadget::PhaseOptimizationOptions {
            verification: Verification::NotRequested,
            ..Default::default()
        },
    )
    .unwrap()
    .program;
    let map = geozx::routing::CouplingMap::new_directed(3, &[(1, 0), (1, 2)], Default::default())
        .unwrap();
    let routed = geozx::routing::route(
        &optimized,
        &map,
        geozx::routing::RoutingOptions {
            verification: Verification::NotRequested,
            ..Default::default()
        },
    )
    .unwrap()
    .program;
    assert_eq!(routed.factor(), program.factor());
    assert_eq!(routed.scalar(), program.scalar());
    let limits = EvaluationLimits {
        max_edges: 4096,
        max_entries: 1 << 16,
        max_work: 100_000_000,
    };
    let expected = read_qasm2_diagram(&source, QasmLimits::default(), DiagramLimits::default())
        .unwrap()
        .evaluate_complex(limits)
        .unwrap();
    let actual = routed
        .to_diagram(DiagramLimits::default())
        .unwrap()
        .evaluate_complex(limits)
        .unwrap();
    for (a, b) in actual.data().iter().zip(expected.data()) {
        assert!((a.re - b.re).abs() < 1e-10 && (a.im - b.im).abs() < 1e-10);
    }
    assert_eq!(
        write_qasm2(&program, QasmLimits::default()),
        Err(Error::UnsupportedQasm)
    );
    let identity = program
        .adjoint(ProgramLimits::default())
        .unwrap()
        .compose(&program, ProgramLimits::default())
        .unwrap();
    assert_eq!(identity.factor(), GlobalFactor::ONE);
    let tensor = program.tensor(&program, ProgramLimits::default()).unwrap();
    assert_eq!(tensor.factor().phase, RationalPhase::new(5, 12).unwrap());
}
#[test]
fn ancilla_free_many_control_gates_match_basis_truth_tables_and_respect_limits() {
    let limits = ProgramLimits::default();
    let program = Program::from_operations(
        4,
        &[Operation::ControlledX {
            controls: vec![0, 1, 2],
            target: 3,
        }],
        limits,
    )
    .unwrap();
    assert_eq!(program.gates().first(), Some(&Gate::H(3)));
    assert_eq!(program.gates().last(), Some(&Gate::H(3)));
    // Verify the internal diagonal exactly with rational phases, including pi/8.
    for input in 0..16 {
        let (output, phase) =
            diagonal_action(&program.gates()[1..program.gates().len() - 1], 4, input);
        assert_eq!(output, input);
        assert_eq!(
            phase,
            if input == 15 {
                RationalPhase::new(1, 1).unwrap()
            } else {
                RationalPhase::ZERO
            }
        );
    }
    let phase = Program::from_operations(
        3,
        &[Operation::ControlledPhase {
            controls: vec![0, 1],
            target: 2,
            angle: RationalAngle::new(1, 4).unwrap(),
        }],
        limits,
    )
    .unwrap();
    for input in 0..8 {
        let (output, p) = diagonal_action(phase.gates(), 3, input);
        assert_eq!(output, input);
        assert_eq!(
            p,
            if input == 7 {
                RationalPhase::new(1, 4).unwrap()
            } else {
                RationalPhase::ZERO
            }
        );
    }
    for operation in [
        Operation::PrepareZero(EuclideanSpace::new(0).standard_site().unwrap()),
        Operation::ProjectZero(0),
    ] {
        assert_eq!(
            Program::from_operations(1, &[operation], limits),
            Err(Error::UnsupportedProgramOperation)
        );
    }
    for operation in [
        Operation::Gate(Gate::H(4)),
        Operation::Swap(1, 1),
        Operation::ControlledX {
            controls: vec![0, 0],
            target: 1,
        },
    ] {
        assert_eq!(
            Program::from_operations(4, &[operation], limits),
            Err(Error::InvalidQubit)
        );
    }
    assert_eq!(
        Program::from_operations(
            1,
            &[Operation::Y(0)],
            ProgramLimits {
                max_gates: 1,
                ..limits
            }
        ),
        Err(Error::ProgramLimit(Some("max_gates")))
    );
    assert_eq!(
        Program::from_operations(
            1,
            &[Operation::Gate(Gate::H(0)), Operation::Gate(Gate::H(0))],
            ProgramLimits {
                max_gates: 1,
                ..limits
            }
        ),
        Err(Error::ProgramLimit(Some("max_gates")))
    );
    let controls: Vec<_> = (0..63).collect();
    assert_eq!(
        Program::from_operations(
            64,
            &[Operation::ControlledPhase {
                controls: controls.clone(),
                target: 63,
                angle: RationalAngle::new(1, 1).unwrap()
            }],
            limits
        ),
        Err(Error::ProgramLimit(None))
    );
    assert!(
        Program::from_operations(
            64,
            &[Operation::ControlledPhase {
                controls,
                target: 63,
                angle: RationalAngle::ZERO
            }],
            limits
        )
        .unwrap()
        .gates()
        .is_empty()
    );
}

fn diagonal_action(gates: &[Gate], qubits: usize, input: usize) -> (usize, RationalPhase) {
    let mut bits = input;
    let mut phase = RationalPhase::ZERO;
    for &gate in gates {
        match gate {
            Gate::Cnot { control, target } => {
                if bits & (1 << (qubits - 1 - control)) != 0 {
                    bits ^= 1 << (qubits - 1 - target);
                }
            }
            Gate::ZPhase { qubit, phase: p } => {
                if bits & (1 << (qubits - 1 - qubit)) != 0 {
                    phase = phase.checked_add(p).unwrap();
                }
            }
            _ => panic!("not a diagonal phase network"),
        }
    }
    (bits, phase)
}

#[test]
fn control_lowering_enforces_every_partial_expansion_budget() {
    let operation = Operation::ControlledPhase {
        controls: vec![0, 1],
        target: 2,
        angle: RationalAngle::new(1, 4).unwrap(),
    };
    // Seven parities of three wires and six CNOT gates.
    let exact = ProgramLimits {
        max_qubits: 3,
        max_gates: 13,
    };
    assert!(Program::from_operations(3, std::slice::from_ref(&operation), exact).is_ok());
    for max_gates in 1..13 {
        assert_eq!(
            Program::from_operations(
                3,
                std::slice::from_ref(&operation),
                ProgramLimits {
                    max_qubits: 3,
                    max_gates
                }
            ),
            Err(Error::ProgramLimit(Some("max_gates")))
        );
    }
    let program = Program::from_operations(
        2,
        &[Operation::ControlledX {
            controls: vec![0],
            target: 1,
        }],
        Default::default(),
    )
    .unwrap();
    assert_eq!(
        program.gates(),
        &[Gate::Cnot {
            control: 0,
            target: 1
        }]
    );
}

#[test]
fn shared_nonclifford_global_phases_do_not_block_exact_transform_checks() {
    let source = format!("{HEADER} qreg q[3]; rz(pi/4) q[0]; t q[0]; cx q[0],q[2];");
    let program = read_qasm2(&source, QasmLimits::default()).unwrap();
    let optimized =
        geozx::phase_gadget::optimize_phase_blocks(&program, Default::default()).unwrap();
    assert_eq!(
        optimized.verification_basis,
        geozx::phase_gadget::PhaseVerificationBasis::ExactMatrixWithSharedFactor
    );
    assert_eq!(optimized.program.factor(), program.factor());
    let map = geozx::routing::CouplingMap::new(3, &[(0, 1), (1, 2)], Default::default()).unwrap();
    let limits = EvaluationLimits {
        max_edges: 2048,
        ..Default::default()
    };
    let routed = geozx::routing::route(
        &program,
        &map,
        geozx::routing::RoutingOptions {
            verification: Verification::Exact(limits),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(
        routed.verification_basis,
        geozx::routing::RoutingVerificationBasis::ExactMatrixWithSharedFactor
    );
    assert_eq!(routed.program.factor(), program.factor());
}
