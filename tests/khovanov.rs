// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{
    Error,
    algebra::{laurent::Laurent, ring::PrimeField},
    topology::*,
};
use std::collections::BTreeMap;

fn homology(strands: usize, word: &[i64], prime: u32) -> KhovanovHomology {
    let limits = TopologyLimits::default();
    let braid = Braid::new(strands, word, &limits).unwrap();
    let link = LinkDiagram::closure(&braid, &limits).unwrap();
    khovanov_homology(&link, PrimeField::new(prime).unwrap(), &limits).unwrap()
}
fn table(entries: &[(i64, i64, usize)]) -> BTreeMap<(i64, i64), usize> {
    entries.iter().map(|&(h, q, n)| ((h, q), n)).collect()
}
#[test]
fn known_homologies_show_the_two_torsion_of_the_trefoil() {
    // One circle is Z[x]/(x^2) in degrees 1 and -1; disjoint circles multiply.
    assert_eq!(
        homology(1, &[], 5).dimensions(),
        &table(&[(0, -1, 1), (0, 1, 1)])
    );
    let two = table(&[(0, -2, 1), (0, 0, 2), (0, 2, 1)]);
    assert_eq!(homology(2, &[], 2).dimensions(), &two);
    // Integral homology of the right-handed trefoil: Z in (0,1), (0,3), (2,5), (3,9)
    // and Z/2 in (3,7). Universal coefficients add (2,7) and (3,7) only over F_2.
    let free = [(0, 1, 1), (0, 3, 1), (2, 5, 1), (3, 9, 1)];
    for prime in [3, 5, 7] {
        let result = homology(2, &[1, 1, 1], prime);
        assert_eq!(result.dimensions(), &table(&free));
        assert_eq!(result.field().modulus(), u64::from(prime));
    }
    let torsion = [&free[..], &[(2, 7, 1), (3, 7, 1)]].concat();
    let result = homology(2, &[1, 1, 1], 2);
    assert_eq!(result.dimensions(), &table(&torsion));
    assert_eq!(result.total_dimension(), 6);
    // Positive Hopf link: Z in (0,0), (0,2), (2,4), (2,6).
    let hopf = table(&[(0, 0, 1), (0, 2, 1), (2, 4, 1), (2, 6, 1)]);
    assert_eq!(homology(2, &[1, 1], 3).dimensions(), &hopf);
}
#[test]
fn homology_is_a_link_invariant_and_categorifies_jones() {
    let limits = TopologyLimits::default();
    for prime in [2, 3] {
        for (strands, word) in [
            (2, vec![1, 1, 1]),
            (2, vec![-1, -1]),
            (3, vec![1, -2, 1, -2]),
            (3, vec![1, 2, 1, -2]),
        ] {
            let base = homology(strands, &word, prime);
            // Conjugation, both stabilizations, and an inserted cancelling pair.
            let top = strands as i64;
            let conjugate = [&[-1], &word[..], &[1]].concat();
            let pair = [&word[..], &[top - 1, 1 - top]].concat();
            for (n, other) in [(strands, conjugate), (strands, pair)] {
                assert_eq!(homology(n, &other, prime), base);
            }
            for sign in [1, -1] {
                let stabilized = [&word[..], &[sign * top]].concat();
                assert_eq!(homology(strands + 1, &stabilized, prime), base);
            }
            // Mirror images are dual over a field.
            let mirror: Vec<_> = word.iter().map(|g| -g).collect();
            let dual = base.dimensions().iter().map(|(&(h, q), &n)| ((-h, -q), n));
            let dual: BTreeMap<_, _> = dual.collect();
            assert_eq!(homology(strands, &mirror, prime).dimensions(), &dual);
            // Euler characteristic: (q + 1/q) V at t^(1/2) = -q.
            let braid = Braid::new(strands, &word, &limits).unwrap();
            let link = LinkDiagram::closure(&braid, &limits).unwrap();
            let jones = jones_polynomial(&link, &limits).unwrap();
            let sign = |e: i64| if e % 2 == 0 { 1 } else { -1 };
            let terms: Vec<_> = jones.terms().map(|(e, c)| (sign(e) * c, e)).collect();
            let circle = Laurent::new(&[(1, 1), (1, -1)]).unwrap();
            let expected = Laurent::new(&terms).unwrap().checked_mul(&circle).unwrap();
            assert_eq!(base.euler_characteristic().unwrap(), expected);
        }
    }
}
#[test]
fn homology_budgets_fail_without_a_partial_result() {
    let limits = TopologyLimits::default();
    let field = PrimeField::new(2).unwrap();
    let close = |n, word: &[i64]| {
        LinkDiagram::closure(&Braid::new(n, word, &limits).unwrap(), &limits).unwrap()
    };
    let trefoil = close(2, &[1, 1, 1]);
    let tight = |max_work| TopologyLimits { max_work, ..limits };
    let enough = (0..).find(|&w| khovanov_homology(&trefoil, field, &tight(w)).is_ok());
    let enough = enough.unwrap();
    for work in (0..enough).step_by(7).chain([enough - 1]) {
        let result = khovanov_homology(&trefoil, field, &tight(work));
        assert_eq!(result, Err(Error::TopologyLimit(Some("max_work"))));
    }
    for wide in [close(2, &[1; 70]), close(64, &[])] {
        let result = khovanov_homology(&wide, field, &limits);
        assert_eq!(result, Err(Error::TopologyLimit(None)));
    }
}
