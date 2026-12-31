// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! List all binary Yang-Baxter operators up to change of basis, place one operator from
//! each orbit on a line, and count SL_2 representations of knot groups.
use geozx::{
    EuclideanSpace, EvaluationLimits, Point,
    algebra::ring::PrimeField,
    representation::{binary_yang_baxter_census, binary_yang_baxter_operator},
    spectrum::{PlacedState, SpectrumOptions},
    topology::{Braid, TopologyLimits, artin_group},
};

fn main() -> geozx::Result<()> {
    let limits = EvaluationLimits::default();
    let census = binary_yang_baxter_census(1 << 16)?;
    println!(
        "{} invertible matrices, {} solutions, {} orbits",
        census.invertible,
        census.solutions.len(),
        census.orbits.len()
    );
    let counts = (census.solutions.len(), census.orbits.len());
    assert_eq!((census.invertible, counts), (20160, (49, 18)));
    // Legs are the outputs i, j and the inputs k, l; sites are at 0 and 1.
    let mut space = EuclideanSpace::new(1);
    let left = space.add_site(Point::new(vec![0.])?)?;
    let right = space.add_site(Point::new(vec![1.])?)?;
    let field = PrimeField::new(2)?;
    println!("mask  size  stabilizer  ranks      ij|kl  ik|jl");
    for orbit in &census.orbits {
        let mask = orbit.members[0];
        let operator = binary_yang_baxter_operator(mask, limits)?;
        let map = operator.forward();
        let mut values = vec![];
        for sites in [[left, left, right, right], [left, right, left, right]] {
            let tensor = map.tensor();
            let placed =
                PlacedState::from_tensor(&field, tensor, space.clone(), sites.to_vec(), limits)?;
            values.push(placed.estimate(SpectrumOptions::default())?.value);
        }
        println!(
            "{mask:04x}  {:4}  {:10}  {:?}  {:.3}  {:.3}",
            orbit.members.len(),
            orbit.stabilizer_order,
            map.flattening_profile(limits.max_work)?,
            values[0],
            values[1]
        );
    }
    let topology = TopologyLimits::default();
    for (name, word) in [("trefoil", &[1, 1, 1][..]), ("Hopf link", &[1, 1])] {
        let group = artin_group(&Braid::new(2, word, &topology)?, &topology)?;
        for p in [2, 3, 5] {
            let count = group.count_sl2_homomorphisms(&PrimeField::new(p)?, 1_000_000)?;
            println!("{name}: {count} homomorphisms to SL_2(F_{p})");
            // SL_2(F_2) is S_3, which has six elements and 6 * 3 commuting pairs. For the
            // trefoil, six more homomorphisms are the nonconstant three-colorings.
            if p == 2 {
                assert_eq!(count, if name == "trefoil" { 6 + 6 } else { 6 * 3 });
            }
        }
    }
    Ok(())
}
