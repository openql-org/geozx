// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
//! From a braid to matrices, a ZX graph, a knot group, and the Jones polynomial.
use geozx::{
    EvaluationLimits, Result,
    algebra::ring::{PrimeField, specialize},
    category::{Functor, ProgramSemantics},
    diagram::DiagramLimits,
    program::ProgramLimits,
    representation::{BraidRepresentation, YangBaxterOperator, kauffman_trace},
    topology::{
        Braid, LinkDiagram, TopologyLimits, jones_polynomial, kauffman_bracket, wirtinger_group,
    },
};
fn main() -> Result<()> {
    let limits = TopologyLimits::default();
    let evaluation = EvaluationLimits::default();
    let trefoil = Braid::new(2, &[1, 1, 1], &limits)?;

    // A braid is a Clifford program, hence a ZX graph, under the Bell representation.
    let programs = ProgramLimits::default();
    let bell = YangBaxterOperator::bell(programs, &ProgramSemantics::default())?;
    let program = BraidRepresentation::new(bell, programs).map(&trefoil)?;
    let graph = program
        .to_diagram(DiagramLimits::default())?
        .to_factored_graph()?;
    println!(
        "Bell representation: ZX graph with {} nodes",
        graph.node_count()
    );

    let link = LinkDiagram::closure(&trefoil, &limits)?;
    let group = wirtinger_group(&link)?;
    println!(
        "Knot group: {} homomorphisms to S3 (6 for the unknot)",
        group.count_symmetric_homomorphisms(3, 100_000)?
    );
    let jones = jones_polynomial(&link, &limits)?;
    let terms: Vec<_> = jones
        .terms()
        .map(|(exponent, coefficient)| format!("{coefficient:+} q^{exponent}"))
        .collect();
    println!("Jones polynomial with q = t^(1/2): {}", terms.join(" "));

    // One polynomial over the integers has compatible values in every coefficient ring.
    let bracket = kauffman_bracket(&link, &limits)?;
    let exact = bracket.evaluate_eighth_root(1)?;
    let field = PrimeField::new(17)?;
    let (root, inverse) = (2, field.invert(2)?);
    assert_eq!(
        field.reduce(exact, root)?,
        specialize(&bracket, &field, &root, &inverse)?
    );
    // The trace carries one extra loop value, which vanishes at this root of unity.
    println!(
        "At A = exp(i pi/4): bracket {:?}, quantum trace {:?}",
        exact.coefficients(),
        kauffman_trace(&trefoil, 1, evaluation)?.coefficients()
    );
    Ok(())
}
