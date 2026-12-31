// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Apply a CNOT to qubits at different sites with explicit transports, and shorten them.
use geozx::{
    circuit::{Circuit, Gate},
    rewrite::{RuleId, Verification, simplify},
    *,
};

fn main() -> Result<()> {
    let mut space = EuclideanSpace::new(2);
    let home = space.add_site(Point::new(vec![0., 0.])?)?;
    let via = space.add_site(Point::new(vec![0., 3.])?)?;
    let remote = space.add_site(Point::new(vec![4., 0.])?)?;
    let mut circuit = Circuit::new(space, vec![home, remote])?;
    circuit.move_qubit(0, via)?;
    circuit.move_qubit(0, remote)?;
    circuit.append(Gate::Cnot {
        control: 0,
        target: 1,
    })?;
    circuit.move_qubit(0, home)?;
    let mut graph = circuit.into_graph();
    let limits = EvaluationLimits::default();
    let before = evaluate(&graph, limits)?;
    let initial_cost = wire_cost(&graph)?;
    let report = simplify(&mut graph, &RuleId::ALL, 128, Verification::Exact(limits))?;
    assert_eq!(evaluate(&graph, limits)?, before);
    for column in 0..4 {
        let expected = if column & 2 != 0 { column ^ 1 } else { column };
        for row in 0..4 {
            assert_eq!(
                before.get(row, column),
                Some(if row == expected {
                    Cyclotomic8::ONE
                } else {
                    Cyclotomic8::ZERO
                })
            );
        }
    }
    println!("Remote CNOT: all 16 matrix entries verified exactly.");
    println!(
        "Approximate transport cost: {} -> {}",
        initial_cost.value,
        wire_cost(&graph)?.value
    );
    println!("Audited rewrite steps: {}", report.steps.len());
    Ok(())
}
