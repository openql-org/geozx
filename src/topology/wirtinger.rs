// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Two independent presentations of the fundamental group of a link complement.
use super::{Braid, LinkDiagram, TopologyLimits};
use crate::{
    Result,
    algebra::{free_group::FreeWord, presentation::Presentation},
    disjoint_set::Union,
};
use std::collections::BTreeMap;

/// One generator per over-arc and one relator per crossing. The usual redundant
/// relator is retained.
pub fn wirtinger_group(link: &LinkDiagram) -> Result<Presentation> {
    let mut over_arcs = Union::new(2 * link.crossings().len());
    for c in link.crossings() {
        over_arcs.join(c.arcs[1], c.arcs[3]);
    }
    let mut names = BTreeMap::new();
    let mut relators = vec![];
    for c in link.crossings() {
        let [under_in, over, under_out] = [c.arcs[0], c.arcs[1], c.arcs[2]].map(|arc| {
            let fresh = names.len();
            FreeWord::generator(*names.entry(over_arcs.root(arc)).or_insert(fresh))
        });
        let over = if c.positive { over } else { over.inverse() };
        // out = over^e * in * over^-e, with at most four letters in the relator.
        let conjugate = over.conjugate(&under_in, 3)?;
        relators.push(conjugate.checked_mul(&under_out.inverse(), 4)?);
    }
    Presentation::new(names.len() + link.free_loops(), relators)
}
/// Artin's presentation of the group of a braid closure: x_i = beta(x_i).
pub fn artin_group(braid: &Braid, limits: &TopologyLimits) -> Result<Presentation> {
    let mut relators = vec![];
    for (i, image) in braid.artin_action(limits)?.iter().enumerate() {
        let bottom = FreeWord::generator(i).inverse();
        relators.push(image.checked_mul(&bottom, limits.max_word)?);
    }
    Presentation::new(braid.strands(), relators)
}
