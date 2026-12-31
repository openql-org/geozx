// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Extraction of multi-controlled gates with and without projected ancillas.
use geozx::{
    Cyclotomic8, Error, EuclideanSpace, EvaluationLimits, Graph, Matrix, RationalAngle,
    RationalPhase, Result,
    circuit::Gate,
    diagram::{DiagramBuilder, DiagramLimits, Operation},
    extraction::{ExtractedCircuit, ExtractionOptions, extract},
    gflow::{GFlowLimits, GFlowSearch, find_gflow},
    graphlike::{GraphLike, GraphLikeLimits, normalize},
    program::{Program, ProgramLimits},
    rewrite::Verification,
};

fn builder(qubits: usize) -> DiagramBuilder {
    let space = EuclideanSpace::new(0);
    let site = space.standard_site().unwrap();
    DiagramBuilder::new(space, vec![site; qubits], DiagramLimits::default()).unwrap()
}
fn graph_like(graph: &Graph) -> GraphLike {
    normalize(
        graph,
        GraphLikeLimits::default(),
        Verification::NotRequested,
    )
    .unwrap()
}
fn extracted(graph: &Graph) -> Result<ExtractedCircuit> {
    let options = ExtractionOptions {
        verification: Verification::NotRequested,
        ..ExtractionOptions::default()
    };
    extract(&graph_like(graph), options)
}
fn evaluate(graph: &Graph) -> Matrix {
    let limits = EvaluationLimits {
        max_edges: 4096,
        max_work: 100_000_000,
        ..EvaluationLimits::default()
    };
    geozx::evaluate(graph, limits).unwrap()
}
fn single(qubits: usize, operation: &Operation) -> Graph {
    let mut b = builder(qubits);
    b.append(operation.clone()).unwrap();
    b.finish().to_graph().unwrap()
}
fn mcz(controls: usize, turns: i128) -> Operation {
    Operation::ControlledPhase {
        controls: (0..controls).collect(),
        target: controls,
        angle: RationalAngle::new(turns, 1).unwrap(),
    }
}
fn ccz() -> Operation {
    mcz(2, 1)
}
fn mcx(controls: usize) -> Operation {
    Operation::ControlledX {
        controls: (0..controls).collect(),
        target: controls,
    }
}
/// Compares numerically, since phases such as pi/8 are outside the exact ring.
fn assert_same(left: &Graph, right: &Graph) {
    let limits = EvaluationLimits {
        max_edges: 4096,
        max_work: 100_000_000,
        ..EvaluationLimits::default()
    };
    let [a, b] = [left, right].map(|g| geozx::numeric::evaluate_complex(g, limits).unwrap());
    assert_eq!(a.data().len(), b.data().len());
    for (x, y) in a.data().iter().zip(b.data()) {
        assert!((x.re - y.re).abs() < 1e-9 && (x.im - y.im).abs() < 1e-9);
    }
}
fn assert_extracts(graph: &Graph) {
    let circuit = extracted(graph).expect("extraction");
    assert_same(&circuit.to_graph().unwrap(), graph);
}

/// The matrices are stated here, not taken from the construction.
#[test]
fn multi_controlled_z_and_x_diagrams_are_exact() {
    for controls in 2..=3 {
        let last = (2 << controls) - 1;
        for turns in [1, 3, -1] {
            let matrix = evaluate(&single(controls + 1, &mcz(controls, turns)));
            for row in 0..=last {
                for column in 0..=last {
                    let value = i128::from(row == column) * if row == last { -1 } else { 1 };
                    assert_eq!(matrix.get(row, column), Some(Cyclotomic8::integer(value)));
                }
            }
        }
        let matrix = evaluate(&single(controls + 1, &mcx(controls)));
        for column in 0..=last {
            let image = if column >= last - 1 {
                column ^ 1
            } else {
                column
            };
            for row in 0..=last {
                let value = i128::from(row == image);
                assert_eq!(matrix.get(row, column), Some(Cyclotomic8::integer(value)));
            }
        }
    }
}

#[test]
fn ccz_extracts() {
    assert_extracts(&single(3, &ccz()));
}
#[test]
fn toffoli_extracts() {
    assert_extracts(&single(3, &mcx(2)));
}
#[test]
fn ccz_as_toffoli_between_h_gates_extracts() {
    let mut b = builder(3);
    b.append(Gate::H(2)).unwrap();
    b.append(mcx(2)).unwrap();
    b.append(Gate::H(2)).unwrap();
    let graph = b.finish().to_graph().unwrap();
    assert_eq!(evaluate(&graph), evaluate(&single(3, &ccz())));
    assert_extracts(&graph);
}
/// The default three-controlled X keeps an ancilla and has no frontier step;
/// the documented alternative is the ancilla-free lowering.
#[test]
fn ancilla_free_lowering_extracts() {
    for (qubits, operation) in [(3, ccz()), (4, mcx(3))] {
        let program = Program::from_operations(
            qubits,
            std::slice::from_ref(&operation),
            ProgramLimits::default(),
        )
        .unwrap();
        let diagram = program.to_diagram(DiagramLimits::default()).unwrap();
        let graph = diagram.to_graph().unwrap();
        assert_same(&graph, &single(qubits, &operation));
        assert_extracts(&graph);
    }
    assert!(matches!(
        extracted(&single(4, &mcx(3))),
        Err(Error::ExtractionStalled)
    ));
}

/// The cause in isolation: exactly the T gate, built with one projected ancilla.
#[test]
fn one_projected_ancilla_is_enough_to_stall() {
    let mut b = builder(1);
    let site = EuclideanSpace::new(0).standard_site().unwrap();
    let ancilla = b.prepare_zero(site).unwrap();
    let cnot = Gate::Cnot {
        control: 0,
        target: ancilla,
    };
    b.append(cnot).unwrap();
    b.append(Gate::ZPhase {
        qubit: ancilla,
        phase: RationalPhase::new(1, 4).unwrap(),
    })
    .unwrap();
    b.append(cnot).unwrap();
    b.project_zero(ancilla).unwrap();
    let graph = b.finish().to_graph().unwrap();

    let matrix = evaluate(&graph);
    let t = Cyclotomic8::from_phase(RationalPhase::new(1, 4).unwrap()).unwrap();
    assert_eq!(matrix.get(0, 1), Some(Cyclotomic8::ZERO));
    assert_eq!(matrix.get(1, 0), Some(Cyclotomic8::ZERO));
    assert_eq!(matrix.get(0, 0), Some(Cyclotomic8::ONE));
    assert_eq!(matrix.get(1, 1), Some(t));

    let g = graph_like(&graph);
    assert!(!matches!(
        find_gflow(&g, GFlowLimits::default()).unwrap(),
        GFlowSearch::Found(_)
    ));
    assert!(matches!(extracted(&graph), Err(Error::ExtractionStalled)));
}
