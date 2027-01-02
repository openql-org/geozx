// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! The quadratic character of conductor five: its factors, also at the ramified prime, and its
//! L-function at 2 with a bound for the truncated product.
use geozx::{
    algebra::rational::{Rational, RationalField},
    arithmetic_curve::{AbelianField, GaloisRepresentation},
    numeric::Complex64,
    *,
};

fn main() -> Result<()> {
    let limits = EvaluationLimits::default();
    // The sheets of this field are the squares and the other units modulo five.
    let field = AbelianField::new(5, &[4], 5)?;
    let values = [Rational::integer(1)?, Rational::integer(-1)?];
    let character = GaloisRepresentation::character(field, RationalField, &values, limits)?;
    for prime in [2, 3, 5, 11] {
        let factor = character.factor(prime)?;
        let value = factor.polynomial()[1].negated();
        println!("p = {prime}: P(z) = 1 - ({}) z", value.numerator());
    }
    let pi = std::f64::consts::PI;
    let expected = 4. * pi * pi / (25. * 5f64.sqrt());
    for bound in [10, 100, 1000] {
        let sum = character.l_value(Complex64::new(2., 0.)?, bound)?;
        let error = (sum.value.re - expected).abs();
        let tail = sum.tail.unwrap_or(f64::INFINITY);
        println!(
            "L(2) up to {bound}: {:.6}, error {error:.1e} <= {tail:.1e}",
            sum.value.re
        );
        assert!(error <= tail);
    }
    Ok(())
}
