// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
//! Informational scaling probe; elapsed times are not test assertions.
use geozx::{
    Graph, Result,
    circuit::{Circuit, Gate},
};
use std::time::Instant;
fn main() -> Result<()> {
    for count in [2000, 4000, 8000, 16000] {
        let space = Graph::default().space().clone();
        let site = space.standard_site().unwrap();
        let mut circuit = Circuit::new(space, vec![site; 32])?;
        let start = Instant::now();
        for index in 0..count {
            circuit.append(Gate::H(index % 32))?;
        }
        let construction = start.elapsed();
        let start = Instant::now();
        for _ in 0..20 {
            circuit.graph().validate()?;
        }
        println!(
            "gates={count}, edges={}, build={construction:?}, mean_validate={:?}",
            circuit.graph().edges().count(),
            start.elapsed() / 20
        );
    }
    Ok(())
}
