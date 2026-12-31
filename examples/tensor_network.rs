// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Place a general tensor network, move a tensor, and compare its geometric functional
//! in characteristic zero and modulo three.
use geozx::{
    Cyclotomic8 as C, EuclideanSpace, EvaluationLimits, Point,
    algebra::ring::{CyclotomicRing, PrimeField, Ring},
    geometry::EuclideanMetric,
    spectrum::{PlacedState, SpectrumOptions},
    tensor_network::*,
};

fn main() -> geozx::Result<()> {
    let limits = EvaluationLimits::default();
    let mut space = EuclideanSpace::new(1);
    let left = space.add_site(Point::new(vec![0.])?)?;
    let middle = space.add_site(Point::new(vec![2.])?)?;
    let right = space.add_site(Point::new(vec![5.])?)?;
    let mut network = TensorNetwork::new(CyclotomicRing, space);
    let matrix = |rows, columns, data: &[i128]| {
        let data = data.iter().map(|&x| C::integer(x)).collect();
        Tensor::new(vec![rows, columns], data)
    };
    // A bond of dimension three joins two tensors with qubit axes.
    let a = network.add_tensor(left, matrix(2, 2, &[1, 0, 0, 1])?)?;
    let b = network.add_tensor(right, matrix(2, 3, &[1, 1, 0, 1, 2, 2])?)?;
    let c = network.add_tensor(right, matrix(3, 2, &[1, 0, 0, 1, 0, 1])?)?;
    let leg = |tensor, axis| Leg { tensor, axis };
    network.bond(leg(a, 1), leg(b, 0))?;
    network.bond(leg(b, 1), leg(c, 0))?;
    network.open(leg(a, 0))?;
    network.open(leg(c, 1))?;
    // The product is [[1, 1], [1, 4]], with determinant three.
    println!("components: {:?}", network.contract(limits)?.data());
    println!("cost: {}", network.wire_cost(&EuclideanMetric)?.value);
    network.relocate(b, middle)?;
    println!(
        "cost after moving b: {}",
        network.wire_cost(&EuclideanMetric)?.value
    );
    println!(
        "improved cost: {}",
        improve_placement(&mut network, &[b], 10)?.value
    );
    let options = SpectrumOptions::default();
    let exact = PlacedState::from_network(&network, limits)?.estimate(options)?;
    let field = PrimeField::new(3)?;
    let reduced = network.base_change(field, |x| field.integer(x.coefficients()[0]))?;
    let modular = PlacedState::from_network(&reduced, limits)?.estimate(options)?;
    println!(
        "functional: {} in characteristic zero, {} modulo 3",
        exact.value, modular.value
    );
    assert_eq!((exact.value, modular.value), (5., 0.));
    Ok(())
}
