// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Compare restoring the placement after every gate with restoring it once at the end.
use geozx::{
    Result,
    circuit::Gate,
    program::Program,
    rewrite::Verification,
    routing::*,
    simplify::{Equivalence, check_equivalence},
};
fn main() -> Result<()> {
    let source = Program::new(
        3,
        vec![
            Gate::Cnot {
                control: 0,
                target: 2
            };
            20
        ],
        Default::default(),
    )?;
    let map = WeightedCouplingMap::new(3, &[(0, 1, 1), (1, 2, 1)], 1, Default::default())?;
    // Each of the 20 gates needs one CNOT. A SWAP has three, moved back every time or once.
    for (placement, cost) in [
        (PlacementPolicy::RestoreEachGate, 20 * (1 + 2 * 3)),
        (PlacementPolicy::RestoreAtEnd, 20 + 2 * 3),
    ] {
        let report = route_weighted(
            &source,
            &map,
            WeightedRoutingOptions {
                placement,
                routing: RoutingOptions {
                    verification: Verification::NotRequested,
                    ..Default::default()
                },
            },
        )?;
        println!(
            "{placement:?}: {} CNOTs; {} movement + {} restoration SWAPs; native cost {}",
            report.routing.cnot_after,
            report.movement_swaps,
            report.restoration_swaps,
            report.native_cost
        );
        assert_eq!(report.native_cost, cost);
        // This proof needs no matrices.
        let relation = check_equivalence(&source, &report.routing.program, 1 << 20)?;
        assert_eq!(relation, Equivalence::Equal);
    }
    Ok(())
}
