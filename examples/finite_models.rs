// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! Finite models around arithmetic curves: local errors, an action groupoid, a cochain
//! complex, and the spectrum on a circle.
use geozx::{
    algebra::{rational::Rational, rational_matrix::RationalMatrix},
    arithmetic_curve::{
        AbelianField, CircleSpectrum, CochainComplex, FiniteAction, FiniteGroup, GramForm,
        LocalNorm, relative_error,
    },
    tensor_network::Tensor,
    *,
};

fn main() -> Result<()> {
    let limits = EvaluationLimits::default();
    // Errors of diag(1, 0) as an approximation of diag(1, 2/3) at three places.
    let (zero, one) = (Rational::ZERO, Rational::ONE);
    let diagonal = |x| Tensor::new(vec![2, 2], vec![one, zero, zero, x]);
    let (tensor, approximation) = (diagonal(Rational::new(2, 3)?)?, diagonal(zero)?);
    for norm in [
        LocalNorm::Prime(2),
        LocalNorm::Prime(3),
        LocalNorm::RealEuclidean,
    ] {
        let error = relative_error(&tensor, &approximation, norm, limits)?;
        println!(
            "{norm:?}: {:.4} bits",
            error.bits().unwrap_or(f64::INFINITY)
        );
    }

    // A group of order two exchanges two of three points.
    let group = FiniteGroup::cyclic(2, limits)?;
    let action = FiniteAction::new(group, 3, vec![0, 1, 2, 1, 0, 2], limits)?;
    let size = action.cardinality()?;
    println!(
        "groupoid: orbits {:?}, {} arrows, cardinality {}/{}",
        action.orbits(),
        action.arrow_count(),
        size.numerator(),
        size.denominator()
    );
    assert_eq!(size, Rational::new(3, 2)?);

    // The edges of a triangle carry one harmonic cycle.
    let edges = RationalMatrix::integers(3, 3, &[-1, 1, 0, 0, -1, 1, 1, 0, -1])?;
    let metrics = vec![GramForm::standard(3, limits)?; 2];
    let triangle = CochainComplex::new(vec![edges], metrics, limits)?;
    println!("triangle: Betti numbers {:?}", triangle.betti_numbers());
    assert_eq!(triangle.harmonic(1, limits)?, [vec![one; 3]]);

    // Frequencies on the orbit over two for the monodromies 1 and -1.
    let orbit = &AbelianField::rationals().orbits_over(2)?[0];
    for phase in [RationalPhase::ZERO, RationalPhase::new(1, 1)?] {
        let spectrum = CircleSpectrum::new(orbit.period(), &[phase], 1, limits)?;
        println!("circle of length log 2: {:.4?}", spectrum.frequencies());
    }
    Ok(())
}
