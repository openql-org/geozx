// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! The deferred factor must also take powers of sqrt(2) that arise from products of scalars.
use geozx::{
    Cyclotomic8, Error, GlobalFactor, Graph, RationalPhase,
    program::{Program, ProgramLimits},
};

fn power_of_two(bits: u32) -> Graph {
    let mut graph = Graph::default();
    graph
        .multiply_scalar(Cyclotomic8::integer(1 << bits))
        .unwrap();
    graph
}

/// 2^62 * 2^62 fits in the coefficients, so no factor is needed.
#[test]
fn product_that_fits() {
    let graph = power_of_two(62);
    for result in [graph.tensor(&graph), graph.compose(&graph)] {
        let result = result.unwrap();
        assert_eq!(result.scalar(), Cyclotomic8::integer(1 << 124));
        assert_eq!(result.factor(), GlobalFactor::ONE);
    }
}

/// 2^64 * 2^64 = sqrt(2)^256 exceeds i128 but is a valid factor.
#[test]
fn product_of_powers_of_two_is_kept_as_factor() {
    let graph = power_of_two(64);
    for result in [graph.tensor(&graph), graph.compose(&graph)] {
        let result = result.expect("product");
        let (scalar, factor) = (result.scalar(), result.factor());
        let bits = scalar.coefficients()[0].ilog2();
        assert_eq!(scalar, Cyclotomic8::integer(1 << bits));
        assert_eq!(factor.sqrt2_power + 2 * i128::from(bits), 256);
    }
}

fn power(sqrt2_power: i128) -> GlobalFactor {
    GlobalFactor {
        sqrt2_power,
        phase: RationalPhase::ZERO,
    }
}
/// left * right must equal value * sqrt(2)^exponent in every multiplying API.
fn check(left: Cyclotomic8, right: Cyclotomic8, value: Cyclotomic8, exponent: i128) {
    let limits = ProgramLimits::default();
    let graph = |c| {
        let mut g = Graph::default();
        g.multiply_scalar(c).unwrap();
        g
    };
    let program = |c| {
        let mut p = Program::new(0, vec![], limits).unwrap();
        p.multiply_scalar(c).unwrap();
        p
    };
    let (a, b) = (graph(left), graph(right));
    let (p, q) = (program(left), program(right));
    let mut multiplied = a.clone();
    multiplied.multiply_scalar(right).unwrap();
    let mut results = vec![(multiplied.scalar(), multiplied.factor())];
    for g in [a.tensor(&b).unwrap(), a.compose(&b).unwrap()] {
        results.push((g.scalar(), g.factor()));
    }
    let mut multiplied = p.clone();
    multiplied.multiply_scalar(right).unwrap();
    for r in [
        multiplied,
        p.tensor(&q, limits).unwrap(),
        p.compose(&q, limits).unwrap(),
    ] {
        results.push((r.scalar(), r.factor()));
    }
    for (scalar, factor) in results {
        let relative = factor.checked_mul(power(-exponent)).unwrap();
        assert_eq!(relative.apply_to_cyclotomic8(scalar), Ok(value));
    }
}
#[test]
fn common_powers_are_moved_exactly() {
    let c = Cyclotomic8::new;
    let big = 1i128 << 64;
    // (1 + w)(3 - w^2) = 3 + 3w - w^2 - w^3, and sqrt(2) = w - w^3.
    check(
        c([big, big, 0, 0], 0),
        c([0, 3 * big, 0, -3 * big], 0),
        c([3, 3, 0, 0], 0),
        257,
    );
    check(
        c([big, big, 0, 0], 0),
        c([3 * big, 0, -big, 0], 0),
        c([3, 3, -1, -1], 0),
        256,
    );
    // Both extremes of the coefficient range: (-2^127)^2 = 2^254, and
    // (2^127 - 1)(w - w^3) keeps its odd part.
    let min = Cyclotomic8::integer(i128::MIN);
    check(min, min, Cyclotomic8::ONE, 508);
    check(
        c([0, i128::MAX, 0, -i128::MAX], 0),
        Cyclotomic8::integer(2),
        Cyclotomic8::integer(i128::MAX),
        3,
    );
    // Denominator exponents beyond u32 move as negative powers.
    let small = c([1, 0, 0, 0], u32::MAX);
    check(small, small, Cyclotomic8::ONE, -4 * i128::from(u32::MAX));
}
#[test]
fn products_outside_the_factored_domain_fail_atomically() {
    let limits = ProgramLimits::default();
    let mut graph = Graph::default();
    graph
        .multiply_scalar(Cyclotomic8::integer(i128::MAX))
        .unwrap();
    let mut program = Program::new(0, vec![], limits).unwrap();
    program
        .multiply_scalar(Cyclotomic8::integer(i128::MAX))
        .unwrap();
    let before = (graph.clone(), program.clone());
    let three = Cyclotomic8::integer(3);
    assert_eq!(graph.multiply_scalar(three), Err(Error::ArithmeticOverflow));
    assert_eq!(
        program.multiply_scalar(three),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!((graph, program), before);

    // The factor's own exponent is bounded as well.
    let mut full = power_of_two(64);
    full.multiply_factor(power(i128::MAX)).unwrap();
    let before = full.clone();
    let result = full.multiply_scalar(Cyclotomic8::integer(1 << 64));
    assert_eq!(result, Err(Error::ArithmeticOverflow));
    assert_eq!(full, before);
}
