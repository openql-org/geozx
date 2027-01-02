// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! Representations of Galois groups, their factors at ramified primes, and values of their
//! L-functions.
use geozx::{
    Cyclotomic8 as C, Error, EvaluationLimits, RationalPhase,
    algebra::{
        rational::{Rational, RationalField},
        ring::{CyclotomicRing, Ring},
    },
    arithmetic_curve::*,
    numeric::Complex64,
    representation::{LinearContext, LinearMap},
};
use std::f64::consts::PI;

const PRIMES: [u32; 9] = [2, 3, 5, 7, 11, 13, 17, 19, 23];

fn limits() -> EvaluationLimits {
    EvaluationLimits::default()
}
fn work(max_work: usize) -> EvaluationLimits {
    EvaluationLimits {
        max_work,
        ..limits()
    }
}
fn field(modulus: u32, fixing: &[u32]) -> AbelianField {
    AbelianField::new(modulus, fixing, 1000).unwrap()
}
fn real(re: f64) -> Complex64 {
    Complex64::new(re, 0.).unwrap()
}
/// The product of two polynomials, without zeros at the end.
fn multiply<R: Ring>(ring: &R, a: &[R::Element], b: &[R::Element]) -> Vec<R::Element>
where
    R::Element: PartialEq,
{
    let zero = ring.integer(0).unwrap();
    let mut product = vec![zero.clone(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            product[i + j] = ring.add(&product[i + j], &ring.mul(x, y).unwrap()).unwrap();
        }
    }
    while product.last() == Some(&zero) {
        product.pop();
    }
    product
}
/// The product of 1 - z^f over the places of a field above a prime.
fn places<R: Ring>(ring: &R, field: &AbelianField, prime: u32) -> Vec<R::Element>
where
    R::Element: PartialEq,
{
    let one = vec![ring.integer(1).unwrap()];
    let orbits = field.orbits_over(prime).unwrap();
    orbits.iter().fold(one, |product, orbit| {
        let mut factor = vec![ring.integer(0).unwrap(); orbit.residue_degree() as usize + 1];
        factor[0] = ring.integer(1).unwrap();
        *factor.last_mut().unwrap() = ring.integer(-1).unwrap();
        multiply(ring, &product, &factor)
    })
}
/// The character of the units modulo n that takes the product of g^e over `generators` to the
/// product of exp(2 pi i e k / order).
fn values(modulus: u32, generators: &[(u32, u32)], k: &[u32]) -> Vec<(u32, u8)> {
    let mut known = vec![(1 % modulus, 0)];
    for (&(g, order), &k) in generators.iter().zip(k) {
        let mut next = vec![];
        for &(x, angle) in &known {
            let (mut x, mut angle) = (x, angle);
            for _ in 0..order {
                next.push((x, angle));
                x = x * g % modulus;
                angle = (angle + k * (8 / order)) % 8;
            }
        }
        known = next;
    }
    known
        .into_iter()
        .map(|(x, angle)| (x, angle as u8))
        .collect()
}
fn character(modulus: u32, values: &[(u32, u8)]) -> GaloisRepresentation<CyclotomicRing> {
    let field = field(modulus, &[]);
    let value = |sheet: &Vec<u32>| values.iter().find(|v| v.0 == sheet[0]).unwrap().1;
    let values: Vec<_> = field.sheets().iter().map(|s| C::omega(value(s))).collect();
    GaloisRepresentation::character(field, CyclotomicRing, &values, limits()).unwrap()
}
/// The value at p of the primitive Dirichlet character: zero if p divides the conductor.
fn primitive(modulus: u32, values: &[(u32, u8)], p: u32) -> C {
    let trivial = |d: &u32| {
        values
            .iter()
            .all(|&(x, angle)| x % d != 1 % d || angle == 0)
    };
    let divisors = (1..=modulus).filter(|d| modulus.is_multiple_of(*d));
    let conductor = divisors.filter(trivial).min().unwrap();
    if conductor.is_multiple_of(p) {
        return C::ZERO;
    }
    let lift = values.iter().find(|v| v.0 % conductor == p % conductor);
    C::omega(lift.unwrap().1)
}

#[test]
fn characters_have_the_factors_of_primitive_dirichlet_characters() {
    type Case = (u32, &'static [(u32, u32)]);
    let cases: [Case; 5] = [
        (5, &[(2, 4)]),
        (8, &[(7, 2), (5, 2)]),
        (12, &[(5, 2), (7, 2)]),
        (15, &[(11, 2), (7, 4)]),
        (16, &[(15, 2), (5, 4)]),
    ];
    for (n, generators) in cases {
        let orders: Vec<_> = generators.iter().map(|g| g.1).collect();
        let count: u32 = orders.iter().product();
        let mut products = vec![vec![C::ONE]; PRIMES.len()];
        for code in 0..count {
            let mut rest = code;
            let k: Vec<_> = orders
                .iter()
                .map(|order| {
                    let digit = rest % order;
                    rest /= order;
                    digit
                })
                .collect();
            let values = values(n, generators, &k);
            assert_eq!(values.len(), count as usize);
            let representation = character(n, &values);
            for (&p, product) in PRIMES.iter().zip(&mut products) {
                let factor = representation.factor(p).unwrap();
                let expected = primitive(n, &values, p);
                let polynomial = factor.polynomial();
                assert_eq!(polynomial, [C::ONE, expected.checked_neg().unwrap()]);
                assert_eq!(
                    (factor.orbit().prime(), factor.orbit().residue_degree()),
                    (p, 1)
                );
                *product = multiply(&CyclotomicRing, product, polynomial);
            }
        }
        // All characters together give the zeta function of the cyclotomic field.
        for (&p, product) in PRIMES.iter().zip(&products) {
            assert_eq!(
                *product,
                places(&CyclotomicRing, &field(n, &[]), p),
                "{n} {p}"
            );
        }
    }
}
#[test]
fn regular_representations_have_the_factors_of_their_fields() {
    let cases: [(u32, &[u32]); 9] = [
        (1, &[]),
        (5, &[4]),
        (7, &[]),
        (7, &[6]),
        (9, &[8]),
        (12, &[]),
        (15, &[4]),
        (20, &[]),
        (21, &[8]),
    ];
    let mut ramified = 0;
    for (n, fixing) in cases {
        let field = field(n, fixing);
        let representation =
            GaloisRepresentation::regular(field.clone(), RationalField, limits()).unwrap();
        for p in PRIMES {
            let factor = representation.factor(p).unwrap();
            let polynomial = factor.polynomial();
            assert_eq!(polynomial.len(), field.degree() + 1);
            let trimmed = multiply(&RationalField, polynomial, &[Rational::ONE]);
            assert_eq!(trimmed, places(&RationalField, &field, p), "{n} {p}");
            // The group elements agree with the orbits on the sheets.
            let inertia = field.inertia(p).unwrap();
            let orbit = &field.orbits_over(p).unwrap()[0];
            assert_eq!(inertia, orbit.inertia_orbits()[0]);
            let next = orbit.inertia_orbits().get(1).unwrap_or(&inertia);
            assert!(next.contains(&field.frobenius(p).unwrap()));
            // Without inertia the restriction changes nothing.
            let whole = factor.monodromy();
            let whole = whole.forward().characteristic_polynomial(whole.context());
            assert_eq!(whole.unwrap() == polynomial, inertia.len() == 1);
            ramified += usize::from(inertia.len() > 1);
        }
    }
    assert!(ramified > 8);
    assert_eq!(field(5, &[]).inertia(6), Err(Error::InvalidModulus));
    assert_eq!(field(5, &[]).frobenius(6), Err(Error::InvalidModulus));
}
#[test]
fn fixed_vectors_do_not_depend_on_the_basis() {
    // The characters modulo 3 and 4 as characters modulo 12, in the basis (1, 0), (1, 1).
    let sign = |x: u32, n: u32| if x % n == 1 { 1 } else { -1 };
    let field = field(12, &[]);
    let context = LinearContext::new(RationalField, 2, limits()).unwrap();
    let maps = field.sheets().iter().map(|sheet| {
        let (a, b) = (sign(sheet[0], 3), sign(sheet[0], 4));
        // S diag(a, b) S^-1 for S = [[1, 1], [0, 1]].
        let data = [a, b - a, 0, b].map(|x| Rational::integer(x).unwrap());
        LinearMap::new(1, 1, &data, &context).unwrap()
    });
    let maps: Vec<_> = maps.collect();
    let representation = GaloisRepresentation::new(field.clone(), maps.clone(), &context).unwrap();
    assert_eq!(representation.maps(), maps);
    assert_eq!(representation.field(), &field);
    assert_eq!(representation.context().dimension(), 2);
    assert!(format!("{representation:?}").starts_with("GaloisRepresentation"));
    for p in PRIMES {
        let value = |n| {
            if p.is_multiple_of(n) || n == 4 && p == 2 {
                0
            } else {
                sign(p, n)
            }
        };
        let linear = |x: i128| [1, -x].map(|c| Rational::integer(c).unwrap());
        let expected = multiply(&RationalField, &linear(value(3)), &linear(value(4)));
        let factor = representation.factor(p).unwrap();
        let polynomial = multiply(&RationalField, factor.polynomial(), &[Rational::ONE]);
        assert_eq!(polynomial, expected, "{p}");
    }
    let invalid = Some(Error::InvalidLocalSystem);
    let new = |maps: Vec<_>| GaloisRepresentation::new(field.clone(), maps, &context).err();
    assert_eq!(new(maps[..3].to_vec()), invalid);
    let mut exchanged = maps.clone();
    exchanged.swap(1, 2);
    exchanged[3] = maps[1].clone();
    assert_eq!(new(exchanged), invalid);
    // Zero maps respect products, but the unit does not act as the identity.
    let zero = LinearMap::new(1, 1, &[Rational::ZERO; 4], &context).unwrap();
    assert_eq!(new(vec![zero; 4]), invalid);
}
#[test]
fn means_over_inertia_need_their_denominators() {
    // Inertia at seven has order six, and 1/6 is not in Z[1/2, zeta]. At five its order is four.
    let regular = |n| {
        let field = field(n, &[]);
        GaloisRepresentation::regular(field, CyclotomicRing, limits()).unwrap()
    };
    let unsupported = Some(Error::UnsupportedCoefficient);
    assert_eq!(regular(7).factor(7).err(), unsupported);
    assert!(regular(5).factor(5).is_ok());
    assert_eq!(regular(5).factor(4).err(), Some(Error::InvalidModulus));
    let (ring, value) = (CyclotomicRing, C::new([12, 0, -24, 36], 1));
    assert_eq!(ring.divide(&value, 24), Ok(C::new([1, 0, -2, 3], 2)));
    assert_eq!(ring.divide(&value, 5).err(), unsupported);
    assert_eq!(ring.divide(&value, 0).err(), unsupported);
    let most = C::new([1, 0, 0, 0], u32::MAX);
    assert_eq!(ring.divide(&most, 2), Err(Error::ArithmeticOverflow));
    let half = RationalField.divide(&Rational::ONE, 2);
    assert_eq!(half, Rational::new(1, 2));
}
#[test]
fn truncated_products_stay_within_their_tail() {
    let zeta = PI * PI / 6.;
    // L(2) of the quadratic character of conductor five is 4 pi^2 / (25 sqrt 5).
    let five = 4. * PI * PI / (25. * 5f64.sqrt());
    let catalan = 0.915_965_594_177_219;
    let quadratic = character(5, &values(5, &[(2, 4)], &[2]));
    // The character modulo four, seen modulo twelve, is not primitive there.
    let modulo_four = character(12, &values(12, &[(5, 2), (7, 2)], &[0, 1]));
    let trivial = character(1, &[(0, 0)]);
    let regular = GaloisRepresentation::regular(field(5, &[4]), CyclotomicRing, limits()).unwrap();
    let cases = [
        (&trivial, zeta),
        (&quadratic, five),
        (&modulo_four, catalan),
        (&regular, zeta * five),
    ];
    for (representation, expected) in cases {
        let mut last = f64::INFINITY;
        for bound in [0, 1, 2, 10, 100, 1000] {
            let sum = representation.l_value(real(2.), bound).unwrap();
            let (error, tail) = ((sum.value.re - expected).abs(), sum.tail.unwrap());
            assert!(
                error <= tail && sum.value.im.abs() < 1e-12,
                "{error} {tail}"
            );
            assert!(tail <= last);
            last = tail;
        }
        assert!(last < 5e-3);
    }
    // The bound is not far from the error: for zeta it is about log(1000) times larger.
    let sum = trivial.l_value(real(2.), 1000).unwrap();
    assert!((sum.value.re - zeta).abs() > sum.tail.unwrap() / 20.);
    // The bound needs the rank: four copies of the trivial representation give zeta(2)^4, and
    // the empty product one differs from it by more than e - 1, the bound for rank one.
    let context = LinearContext::new(CyclotomicRing, 4, limits()).unwrap();
    let identity = (0..16).map(|k| if k % 5 == 0 { C::ONE } else { C::ZERO });
    let identity = LinearMap::new(1, 1, &identity.collect::<Vec<_>>(), &context).unwrap();
    let four = GaloisRepresentation::new(field(1, &[]), vec![identity], &context).unwrap();
    let sum = four.l_value(real(2.), 1).unwrap();
    assert_eq!(sum.value.re, 1.);
    assert!(zeta.powi(4) - 1. > 1f64.exp_m1());
    assert!(zeta.powi(4) - 1. <= sum.tail.unwrap());
    // At 1 the series does not converge absolutely, and near 1 the bound is too large.
    for s in [0.5, 1., 1.0001] {
        assert_eq!(quadratic.l_value(real(s), 10).unwrap().tail, None);
    }
}
#[test]
fn work_of_representations_is_bounded() {
    let limit = Some(Error::EvaluationLimit(Some("max_work")));
    let regular = |w| GaloisRepresentation::regular(field(5, &[]), RationalField, work(w));
    // Products of 4^2 pairs of matrices of size four.
    assert!(regular(1024).is_ok());
    assert_eq!(regular(1023).err(), limit);
    let one = |w| {
        let value = [Rational::ONE];
        let field = AbelianField::rationals();
        GaloisRepresentation::character(field, RationalField, &value, work(w)).unwrap()
    };
    // The bound ten, and for each of four primes the modulus one and the rank one.
    assert_eq!(one(18).local_system(10).unwrap().factors().len(), 4);
    assert_eq!(one(17).local_system(10).err(), limit);
    assert_eq!(one(9).local_system(10).err(), limit);
}

/// The permutation of the basis with cycles of the given lengths.
fn cycles(lengths: &[usize]) -> Monodromy<CyclotomicRing> {
    let n = lengths.iter().sum();
    let context = LinearContext::new(CyclotomicRing, n, limits()).unwrap();
    let mut data = vec![C::ZERO; n * n];
    let mut start = 0;
    for &length in lengths {
        for k in 0..length {
            data[(start + (k + 1) % length) * n + start + k] = C::ONE;
        }
        start += length;
    }
    Monodromy::unitary(LinearMap::new(1, 1, &data, &context).unwrap(), &context).unwrap()
}
#[test]
fn eigenphases_of_permutations_are_roots_of_unity_of_their_lengths() {
    for lengths in [
        &[1][..],
        &[7],
        &[9],
        &[5, 3, 1],
        &[4, 2, 2],
        &[6, 3],
        &[11],
        &[16],
    ] {
        let mut expected: Vec<_> = lengths
            .iter()
            .flat_map(|&n| (0..n).map(move |k| (2 * k as i128, n as i128)))
            .collect();
        expected.sort_by(|a, b| (a.0 * b.1).cmp(&(b.0 * a.1)));
        let phases = expected
            .iter()
            .map(|&(a, n)| RationalPhase::new(a, n).unwrap());
        let found = cycles(lengths).eigenphases().unwrap();
        assert_eq!(found, phases.collect::<Vec<_>>(), "{lengths:?}");
    }
}
#[test]
fn eigenphases_include_factors_and_reject_other_numbers() {
    // zeta times a cycle of length three: the eigenvalues are zeta times cube roots of unity.
    let cycle = cycles(&[3]);
    let context = cycle.context();
    let data = cycle.forward().tensor().data().iter();
    let data: Vec<_> = data.map(|x| x.checked_mul(C::omega(1)).unwrap()).collect();
    let turned = LinearMap::new(1, 1, &data, context).unwrap();
    let found = Monodromy::unitary(turned, context).unwrap().eigenphases();
    let expected = [(1, 4), (11, 12), (19, 12)].map(|(a, b)| RationalPhase::new(a, b).unwrap());
    assert_eq!(found.unwrap(), expected);
    // For H T, trace^2 / det = -(1 - zeta)^2 / (2 zeta) = 1 - 1/sqrt 2. For two roots of unity
    // it is an algebraic integer, but the minimal polynomial here is 2 x^2 - 4 x + 1.
    let context = LinearContext::new(CyclotomicRing, 2, limits()).unwrap();
    let (h, t) = (C::inv_sqrt_two(), C::omega(1));
    let ht = h.checked_mul(t).unwrap();
    let map = LinearMap::new(1, 1, &[h, ht, h, ht.checked_neg().unwrap()], &context).unwrap();
    let phases = Monodromy::unitary(map, &context).unwrap().eigenphases();
    assert_eq!(phases, Err(Error::UnsupportedPhase));
    // The trivial map of rank one is found at the eighth roots of unity.
    let one = |w| {
        let context = LinearContext::new(CyclotomicRing, 1, work(w)).unwrap();
        let map = LinearMap::new(1, 1, &[C::ONE], &context).unwrap();
        Monodromy::unitary(map, &context).unwrap().eigenphases()
    };
    assert_eq!(one(64).unwrap(), [RationalPhase::ZERO]);
    assert_eq!(one(63), Err(Error::EvaluationLimit(Some("max_work"))));
}
