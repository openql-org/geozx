// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Simplify a circuit with two Toffoli gates as H-boxes, turn a CCZ box into a circuit,
//! and bound the cut ranks of a placed diagram by its shared labels.
use geozx::{
    Cyclotomic8 as C, EuclideanSpace, EvaluationLimits, Point, Result, SiteId,
    algebra::ring::CyclotomicRing,
    program::ProgramLimits,
    rewrite::Verification,
    simplify::extract_program,
    spectrum::{PlacedState, SpectrumOptions},
    zh::{ZhDiagram, ZhKind, ZhNodeId, ZhOptions},
};

type Diagram = ZhDiagram<CyclotomicRing>;
/// Join Z spiders to a new H-box.
fn join(d: &mut Diagram, site: SiteId, a: C, spiders: &[ZhNodeId]) -> Result<()> {
    let h = d.add_node(ZhKind::H(a), site)?;
    spiders.iter().try_for_each(|&z| d.connect(h, z))
}
fn open(d: &mut Diagram, site: SiteId, z: ZhNodeId) -> Result<ZhNodeId> {
    let end = d.add_node(ZhKind::Boundary, site)?;
    d.connect(z, end)?;
    Ok(end)
}

fn main() -> Result<()> {
    let limits = EvaluationLimits::default();
    let minus = C::integer(-1);
    let mut space = EuclideanSpace::new(2);
    let mut sites = vec![];
    for x in [[0., 0.], [3., 0.], [0., 4.]] {
        sites.push(space.add_site(Point::new(x.to_vec())?)?);
    }

    // H, CCZ, H on the target t, twice. The spiders t[k] are the target between gates.
    let mut d = Diagram::new(CyclotomicRing, space.clone())?;
    let controls = [
        d.add_node(ZhKind::Z, sites[0])?,
        d.add_node(ZhKind::Z, sites[1])?,
    ];
    let mut t = vec![];
    for _ in 0..5 {
        t.push(d.add_node(ZhKind::Z, sites[2])?);
    }
    for k in 0..4 {
        join(&mut d, sites[2], minus, &t[k..k + 2])?;
        d.multiply_scalar(&C::inv_sqrt_two())?;
        if k % 2 == 1 {
            join(&mut d, sites[2], minus, &[controls[0], controls[1], t[k]])?;
        }
    }
    let (mut inputs, mut outputs) = (vec![], vec![]);
    for (k, (first, last)) in [
        (controls[0], controls[0]),
        (controls[1], controls[1]),
        (t[0], t[4]),
    ]
    .into_iter()
    .enumerate()
    {
        inputs.push(open(&mut d, sites[k], first)?);
        outputs.push(open(&mut d, sites[k], last)?);
    }
    d.set_boundaries(inputs, outputs)?;
    let before = d.nodes().count();
    let value = d.evaluate(limits)?;
    let report = d.simplify(ZhOptions::default())?;
    println!(
        "two Toffoli gates: {before} nodes to {}, {report:?}",
        d.nodes().count()
    );
    assert_eq!(d.evaluate(limits)?, value);

    // CCZ as one box whose outputs move around a triangle with sides 3, 4, 5, then as a ZX
    // graph and a circuit.
    let mut d = Diagram::new(CyclotomicRing, space.clone())?;
    let mut z = vec![];
    let (mut inputs, mut outputs) = (vec![], vec![]);
    for (k, &site) in sites.iter().enumerate() {
        let spider = d.add_node(ZhKind::Z, site)?;
        inputs.push(open(&mut d, site, spider)?);
        outputs.push(open(&mut d, sites[(k + 1) % 3], spider)?);
        z.push(spider);
    }
    join(&mut d, sites[0], minus, &z)?;
    d.set_boundaries(inputs, outputs)?;
    let graph = d.to_graph(100)?.forget_geometry()?;
    let check = Verification::Exact(limits);
    let program = extract_program(&graph, ProgramLimits::default(), 1 << 20, check)?;
    println!(
        "CCZ: {:?} T gates, {} CNOT gates",
        program.t_count(),
        program.cnot_count()
    );

    // Every phase is 1 modulo the prime above two, so removing the boxes bounds all ranks.
    let labels = d.shared_labels()?;
    let state = PlacedState::from_network(&d.to_network(limits)?, limits)?;
    println!(
        "CCZ functional: {} from shared labels, {} in total",
        labels.product.weighted_length()?,
        state.estimate(SpectrumOptions::default())?.value
    );
    Ok(())
}
