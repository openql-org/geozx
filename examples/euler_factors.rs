// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! Take the traces of a braid's powers from closed ZX diagrams and from its matrix, and use
//! braids as the monodromies of a local system on the orbits over small primes.
use geozx::{
    algebra::ring::CyclotomicRing,
    arithmetic_curve::{AbelianField, ComplexEmbedding, LocalSystem, Monodromy, diagram_traces},
    category::{Functor, ProgramSemantics},
    numeric::Complex64,
    program::ProgramLimits,
    representation::{BraidRepresentation, YangBaxterOperator},
    topology::{Braid, TopologyLimits},
    *,
};

fn main() -> Result<()> {
    let limits = EvaluationLimits::default();
    let programs = ProgramLimits::default();
    let bell = YangBaxterOperator::bell(programs, &ProgramSemantics::default())?;
    let representation = BraidRepresentation::new(bell, programs);
    let rationals = AbelianField::rationals();
    let mut places = vec![];
    for (prime, word) in [(2, &[1][..]), (3, &[1, 1]), (5, &[-1])] {
        let braid = Braid::new(2, word, &TopologyLimits::default())?;
        let graph = representation.map(&braid)?.to_graph()?;
        let monodromy = Monodromy::of_diagram(&graph, limits)?;
        let map = monodromy.forward();
        let traces = map.trace_powers(3, monodromy.context())?;
        assert_eq!(diagram_traces(&graph, 3, limits)?, traces);
        let polynomial = map.characteristic_polynomial(monodromy.context())?;
        let show = |values: &[Cyclotomic8]| -> Result<String> {
            let values = values.iter().map(|c| CyclotomicRing.embed(c));
            let values = values.map(|z| z.map(|z| format!("{:.3}{:+.3}i", z.re, z.im)));
            Ok(values.collect::<Result<Vec<_>>>()?.join(", "))
        };
        println!("p = {prime}, braid {word:?}");
        println!("  det(1 - z A): {}", show(&polynomial)?);
        println!("  closed diagrams: {}", show(&traces)?);
        places.push((rationals.orbits_over(prime)?.remove(0), monodromy));
    }
    let system = LocalSystem::new(places)?;
    let s = Complex64::new(1., 0.)?;
    let value = system.euler_product(s)?;
    println!("L(1) = {:.6} + {:.6} i", value.re, value.im);
    let closed = system.minus_log_derivative(s)?;
    for rounds in [2, 8] {
        let partial = system.minus_log_derivative_series(s, rounds)?;
        let (re, im) = (partial.value.re - closed.re, partial.value.im - closed.im);
        let (error, bound) = (re.hypot(im), partial.tail.unwrap_or(f64::INFINITY));
        println!("-L'/L after {rounds} rounds: error {error:.6} <= {bound:.6}");
        assert!(error <= bound + 1e-12);
    }
    Ok(())
}
