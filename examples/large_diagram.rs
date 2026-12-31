// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Build diagrams with up to 100000 CNOT gates. Elapsed times are only informative.
use geozx::{
    EuclideanSpace, Result,
    circuit::Gate,
    diagram::{DiagramBuilder, DiagramLimits},
};
use std::time::Instant;
fn main() -> Result<()> {
    for gates in [25000usize, 50000, 100000] {
        let space = EuclideanSpace::new(0);
        let site = space.standard_site().unwrap();
        let mut builder = DiagramBuilder::new(
            space,
            vec![site; 2],
            DiagramLimits {
                max_vertices: 2 * gates + 4,
            },
        )?;
        let start = Instant::now();
        for _ in 0..gates {
            builder.append(Gate::Cnot {
                control: 0,
                target: 1,
            })?;
        }
        let elapsed = start.elapsed();
        let diagram = builder.finish();
        diagram.unscaled_graph().validate()?;
        println!(
            "gates={gates}, vertices={}, edges={}, factor_sqrt2_power={}, construction={elapsed:?}",
            diagram.unscaled_graph().node_count(),
            diagram.unscaled_graph().edge_count(),
            diagram.factor().sqrt2_power
        );
    }
    Ok(())
}
