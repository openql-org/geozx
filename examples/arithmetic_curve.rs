// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! List the closed orbits over small primes for the field of Clifford+T amplitudes, and compare
//! the height of a two-qubit circuit with its gaps at all places. Then find the valuations of a
//! rational number and the heights of a rational matrix.
use geozx::{
    algebra::rational::Rational,
    arithmetic_curve::{
        AbelianField, CutPrices, ProjectiveHeight, absolute_value_product, prime_valuations,
    },
    qasm::{QasmLimits, read_qasm2},
    tensor_network::Tensor,
    *,
};

fn main() -> Result<()> {
    let limits = EvaluationLimits::default();
    let eighth = AbelianField::new(8, &[], 8)?;
    println!("p   places  e  f  period");
    for prime in [2, 3, 5, 7, 17] {
        let orbits = eighth.orbits_over(prime)?;
        let (e, f) = (orbits[0].ramification(), orbits[0].residue_degree());
        let period = orbits[0].period();
        println!("{prime:<3} {:6}  {e}  {f}  {period:.4}", orbits.len());
        assert_eq!(orbits.len() * (e * f) as usize, eighth.degree());
    }
    let source = "OPENQASM 2.0; include \"qelib1.inc\"; qreg q[2];
        h q[0]; cx q[0],q[1]; t q[1]; h q[0]; t q[0]; h q[1];";
    let graph = read_qasm2(source, QasmLimits::default())?.to_graph()?;
    let matrix = evaluate(&graph, limits)?;
    // One axis for each output and input qubit. First cut outputs from inputs, and then the
    // first qubit from the second.
    let tensor = Tensor::new(vec![2; 4], matrix.data().to_vec())?;
    for (name, rows) in [
        ("outputs | inputs", [true, true, false, false]),
        ("qubit 0 | qubit 1", [true, false, true, false]),
    ] {
        let prices = CutPrices::new(&tensor, &rows, limits)?;
        let (gap, bound) = (prices.total_gap(1., 1.)?, prices.gap_bound(1.)?);
        println!(
            "{name}: rank {}, height {:.4}, gaps {gap:.4} <= {bound:.4}",
            prices.rank(),
            prices.height()
        );
        for place in prices.places() {
            println!(
                "  over {}: valuations {:?}",
                place.prime(),
                place.valuations()
            );
        }
        assert!(gap <= bound + 1e-12);
    }
    let places = prime_valuations(Rational::new(12, 5)?, limits)?;
    for place in &places {
        println!("12/5 at {}: {}", place.prime(), place.valuation());
    }
    let product = absolute_value_product(Rational::new(12, 5)?, &places)?;
    assert_eq!(product, Rational::ONE);
    let (zero, one) = (Rational::ZERO, Rational::ONE);
    let matrix = Tensor::new(vec![2, 2], vec![one, zero, zero, Rational::new(2, 3)?])?;
    let height = ProjectiveHeight::new(&matrix, limits)?;
    println!(
        "diag(1, 2/3): {:?}, heights {:.4} and {:.4}",
        height.primitive(),
        height.sup(),
        height.euclidean()
    );
    Ok(())
}
