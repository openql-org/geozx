// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use super::{
    GraphGadgetOptions, GraphGadgetReport, GraphGadgetStep,
    detect::{Gadget, charge, find_pair},
};
use crate::error::within;
use crate::{
    Error, RationalPhase, Result,
    graphlike::{GraphLike, scale_sqrt, verify},
    rewrite::{SemanticVerification, StopReason, Verification},
};

fn merge(graph: &GraphLike, a: Gadget, b: Gadget) -> Result<(GraphLike, GraphGadgetStep)> {
    let phases_before = [
        graph.graph().node(a.leaf)?.phase.unwrap(),
        graph.graph().node(b.leaf)?.phase.unwrap(),
    ];
    let phase_after = phases_before[0].checked_add(phases_before[1])?;
    let mut changed = graph.graph().clone();
    let scalar_before = changed.scalar();
    let factor_before = changed.factor();
    let mut removed = vec![b.axel, b.leaf];
    let retained_leaf = if phase_after == RationalPhase::ZERO {
        removed.extend([a.axel, a.leaf]);
        None
    } else {
        changed.set_phase(a.leaf, phase_after)?;
        Some(a.leaf)
    };
    for &id in &removed {
        changed.remove_node(id)?;
    }
    // Each normalized gadget contributes sqrt(2)^(1-|support|).
    let power = (1 - a.support.len() as i128) * if retained_leaf.is_some() { 1 } else { 2 };
    scale_sqrt(&mut changed, power)?;
    let scalar_after = changed.scalar();
    let factor_after = changed.factor();
    Ok((
        GraphLike::new(changed)?,
        GraphGadgetStep {
            support: a.support,
            removed,
            retained_leaf,
            phases_before,
            phase_after,
            scalar_before,
            scalar_after,
            factor_before,
            factor_after,
        },
    ))
}

/// Merge equal-support, nonzero phase leaves through zero-phase internal axels.
/// The source is immutable; every normalized-H scalar is retained.
pub fn fuse_phase_gadgets(
    source: &GraphLike,
    options: GraphGadgetOptions,
) -> Result<GraphGadgetReport> {
    let original = source.graph();
    for (amount, limit, name) in [
        (original.node_count(), options.max_vertices, "max_vertices"),
        (original.edge_count(), options.max_edges, "max_edges"),
    ] {
        within(Some(amount), limit, name, Error::GraphLikeLimit)?;
    }
    let mut work = options.max_work;
    charge(
        &mut work,
        original
            .node_count()
            .checked_add(original.edge_count())
            .ok_or(Error::GraphLikeLimit(None))?,
    )?;
    let mut changed = source.clone();
    let mut steps = vec![];
    let stop = loop {
        let Some((a, b)) = find_pair(&changed, options, &mut work)? else {
            break StopReason::NoMatch;
        };
        if steps.len() == options.max_steps {
            break StopReason::StepLimit;
        }
        let support_cost = a
            .support
            .len()
            .checked_mul(2)
            .ok_or(Error::GraphLikeLimit(None))?;
        let cost = changed
            .graph()
            .edge_count()
            .checked_mul(5)
            .and_then(|n| n.checked_add(changed.graph().node_count()))
            .and_then(|n| n.checked_add(support_cost))
            .ok_or(Error::GraphLikeLimit(None))?;
        charge(&mut work, cost)?;
        let (next, step) = merge(&changed, a, b)?;
        changed = next;
        steps.push(step);
    };
    let semantics = if steps.is_empty() {
        match options.verification {
            Verification::Exact(_) => SemanticVerification::Exact,
            Verification::NotRequested => SemanticVerification::NotRequested,
        }
    } else {
        verify(original, changed.graph(), options.verification)?
    };
    Ok(GraphGadgetReport {
        graph: changed,
        steps,
        stop,
        work_consumed: options.max_work - work,
        semantics,
    })
}
