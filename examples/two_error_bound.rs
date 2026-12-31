// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Weigh a copied index on a triangle, then hide a wire in rank one by combining an error
//! divisible by a power of two with an error that is small in the real norm.
use geozx::{
    Cyclotomic8 as C, EuclideanSpace, EvaluationLimits, Point,
    algebra::ring::CyclotomicRing,
    arithmetic_tensor::{LabelProduct, SharedLabel},
    tensor_network::Tensor,
};

fn main() -> geozx::Result<()> {
    let limits = EvaluationLimits::default();
    let mut space = EuclideanSpace::new(2);
    let mut sites = vec![];
    for point in [[0., 0.], [1., 0.], [0.5, 0.75f64.sqrt()]] {
        sites.push(space.add_site(Point::new(point.to_vec())?)?);
    }
    let label = |sites: &[_]| SharedLabel {
        dimension: 2,
        sites: sites.to_vec(),
    };
    let copied = LabelProduct::new(space.clone(), vec![label(&sites)])?;
    // Half of the perimeter.
    let length = copied.weighted_length()?;
    println!("one bit copied to a unit triangle: {length}");
    assert!((length - 1.5).abs() < 1e-12);
    let wire = LabelProduct::new(space, vec![label(&sites[..2])])?;
    println!("l  rank(Z)  bound for rank(Z)");
    for l in [1, 2, 4, 8, 16, 32] {
        let entry = |n: i128, e| C::new([n, 0, 0, 0], e);
        let large = 1 << l;
        let z = vec![entry(1, 0), entry(large, 0), entry(1, l), entry(1, 0)];
        let z = Tensor::new(vec![2, 2], z)?;
        let g = vec![C::ZERO, entry(-large, 0), C::ZERO, C::ZERO];
        let g = Tensor::new(vec![2, 2], g)?;
        let bound = wire.two_error_bound(&z, &g, limits)?;
        let rank = z.flattening_rank(&CyclotomicRing, &[true, false], limits.max_work)?;
        let bound = 2. * bound.retained_rank_ratio();
        println!("{l:2}  {rank}  {bound:.6}");
        assert!(rank == 1 && bound <= 1.);
    }
    Ok(())
}
