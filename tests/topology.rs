// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
#[path = "common/random.rs"]
mod random;
use geozx::{
    Cyclotomic8 as C, Error, EvaluationLimits, Matrix,
    algebra::{
        free_group::{FreeWord, Letter},
        laurent::Laurent,
        presentation::Presentation,
        ring::{CyclotomicRing, PrimeField, Ring, specialize},
    },
    category::*,
    circuit::Gate,
    diagram::DiagramLimits,
    program::{Program, ProgramLimits},
    representation::*,
    topology::*,
};
use random::Random;

const L: TopologyLimits = TopologyLimits {
    max_strands: 64,
    max_crossings: 4096,
    max_word: 100_000,
    max_work: 100_000_000,
};
fn braid(n: usize, word: &[i64]) -> Braid {
    Braid::new(n, word, &L).unwrap()
}
fn closure(n: usize, word: &[i64]) -> LinkDiagram {
    LinkDiagram::closure(&braid(n, word), &L).unwrap()
}
/// Jones polynomial from (coefficient, exponent of t^(1/2)) terms.
fn poly(terms: &[(i128, i64)]) -> Laurent {
    Laurent::new(terms).unwrap()
}
fn jones(n: usize, word: &[i64]) -> Laurent {
    jones_polynomial(&closure(n, word), &L).unwrap()
}
fn random_word(random: &mut Random, strands: usize, length: usize) -> Vec<i64> {
    (0..length)
        .map(|_| {
            let position = random.below(strands - 1) as i64 + 1;
            position * [1, -1][random.below(2)]
        })
        .collect()
}
const TREFOIL: (usize, &[i64]) = (2, &[1, 1, 1]);
const FIGURE_EIGHT: (usize, &[i64]) = (3, &[1, -2, 1, -2]);

#[test]
fn jones_polynomials_match_the_published_table() {
    // Rolfsen-table values; positive crossings give the right-handed trefoil.
    assert_eq!(jones(1, &[]), Laurent::one());
    assert_eq!(jones(2, &[1]), Laurent::one());
    assert_eq!(jones(2, &[-1]), Laurent::one());
    assert_eq!(jones(2, &[]), poly(&[(-1, 1), (-1, -1)]));
    assert_eq!(jones(2, &[1, 1]), poly(&[(-1, 1), (-1, 5)]));
    assert_eq!(
        jones(TREFOIL.0, TREFOIL.1),
        poly(&[(1, 2), (1, 6), (-1, 8)])
    );
    assert_eq!(jones(2, &[-1, -1, -1]), poly(&[(1, -2), (1, -6), (-1, -8)]));
    assert_eq!(
        jones(FIGURE_EIGHT.0, FIGURE_EIGHT.1),
        poly(&[(1, -4), (-1, -2), (1, 0), (-1, 2), (1, 4)])
    );
    assert_eq!(
        jones(2, &[1; 5]),
        poly(&[(1, 4), (1, 8), (-1, 10), (1, 12), (-1, 14)])
    );
}
#[test]
fn jones_is_invariant_under_markov_moves_and_reversed_by_mirrors() {
    let mut random = Random(0x1234_5678_9abc_def1);
    for case in 0..60 {
        let n = 2 + case % 3;
        let word = random_word(&mut random, n, case % 7);
        let expected = jones(n, &word);
        // Conjugation exercises Reidemeister II and III; stabilization exercises I.
        for sign in [1, -1] {
            let mut conjugated = vec![sign];
            conjugated.extend(&word);
            conjugated.push(-sign);
            assert_eq!(jones(n, &conjugated), expected);
            let mut stabilized = word.clone();
            stabilized.push(sign * n as i64);
            assert_eq!(jones(n + 1, &stabilized), expected);
        }
        let link = closure(n, &word);
        let mirror = link.mirror();
        let negated: Vec<_> = word.iter().map(|x| -x).collect();
        let reversed: Vec<_> = expected.terms().map(|(e, c)| (c, -e)).collect();
        assert_eq!(jones_polynomial(&mirror, &L).unwrap(), poly(&reversed));
        assert_eq!(jones(n, &negated), poly(&reversed));
        assert_eq!(mirror.mirror(), link);
        assert_eq!(mirror.writhe(), -link.writhe());
        assert_eq!(mirror.components(), link.components());
        assert!(LinkDiagram::new(mirror.crossings().to_vec(), mirror.free_loops(), &L).is_ok());
    }
}
#[test]
fn matrix_functor_reproduces_the_state_sum_at_roots_of_unity() {
    let limits = EvaluationLimits::default();
    let mut random = Random(0x0dd0_feed_1234_4321);
    for case in 0..24 {
        let n = 1 + case % 4;
        let word = if n == 1 {
            vec![]
        } else {
            random_word(&mut random, n, case % 6)
        };
        let bracket = kauffman_bracket(&closure(n, &word), &L).unwrap();
        // The trace assigns -A^2 - A^-2 to a circle; the bracket assigns 1.
        let full = bracket.checked_mul(&poly(&[(-1, 2), (-1, -2)])).unwrap();
        for power in 0..8 {
            assert_eq!(
                kauffman_trace(&braid(n, &word), power, limits).unwrap(),
                full.evaluate_eighth_root(power).unwrap()
            );
        }
    }
}
#[test]
fn specialization_is_compatible_with_reduction_at_primes() {
    let bracket = kauffman_bracket(&closure(FIGURE_EIGHT.0, FIGURE_EIGHT.1), &L).unwrap();
    // 2^4 = -1 mod 17, 3^4 = -1 mod 41, 10^4 = -1 mod 73.
    for (p, root) in [(17, 2), (41, 3), (73, 10)] {
        let field = PrimeField::new(p).unwrap();
        assert_eq!(field.modulus(), u64::from(p));
        let inverse = field.invert(root).unwrap();
        assert_eq!(field.mul(&root, &inverse), Ok(1));
        // Z[A, A^-1] -> Z[1/2, zeta] -> F_p agrees with Z[A, A^-1] -> F_p.
        let exact = bracket.evaluate_eighth_root(1).unwrap();
        assert_eq!(
            field.reduce(exact, root),
            specialize(&bracket, &field, &root, &inverse)
        );
        // Reduction is a ring homomorphism, including denominators.
        let a = C::new([3, -1, 4, 1], 2);
        let b = C::new([-5, 9, 2, -6], 3);
        let [ra, rb] = [a, b].map(|x| field.reduce(x, root).unwrap());
        assert_eq!(
            field.reduce(a.checked_mul(b).unwrap(), root),
            field.mul(&ra, &rb)
        );
        assert_eq!(
            field.reduce(a.checked_add(b).unwrap(), root),
            field.add(&ra, &rb)
        );
    }
    let field = PrimeField::new(17).unwrap();
    // The defining value at a unit that is not an eighth root: 3 * 6 = 18 = 1.
    let p = poly(&[(2, 3), (-1, -2)]);
    assert_eq!(
        specialize(&p, &field, &3, &6),
        Ok((2 * 27 - 36i64).rem_euclid(17) as u64)
    );
    assert_eq!(specialize(&p, &field, &3, &5), Err(Error::InvalidUnit));
    assert_eq!(field.reduce(C::ONE, 3), Err(Error::InvalidUnit));
    assert_eq!(field.invert(34), Err(Error::InvalidUnit));
    let two = PrimeField::new(2).unwrap();
    assert_eq!(two.invert(1), Ok(1));
    assert_eq!(two.reduce(C::ONE, 1), Err(Error::InvalidUnit));
    for modulus in [0, 1, 4, 9, 91, u32::MAX] {
        assert_eq!(PrimeField::new(modulus), Err(Error::InvalidModulus));
    }
    // The largest 32-bit prime does not overflow: (-1)(-1) = 1.
    let large = PrimeField::new(4_294_967_291).unwrap();
    let minus = large.integer(-1).unwrap();
    assert_eq!(large.mul(&minus, &minus), Ok(1));
    assert_eq!(
        CyclotomicRing.power(&C::integer(2), 127),
        Err(Error::ArithmeticOverflow)
    );
}
#[test]
fn knot_groups_have_the_known_symmetric_quotients() {
    // Homomorphisms to S3. Z gives 6; trefoil relation aba = bab adds the six ordered
    // pairs of distinct transpositions; Z^2 gives 6 * 3 conjugacy classes; F2 gives 36.
    // The figure-eight determinant 5 admits no three-coloring.
    for (n, word, expected) in [
        (1, &[][..], 6),
        (2, &[1], 6),
        (TREFOIL.0, TREFOIL.1, 12),
        (2, &[-1, -1, -1], 12),
        (FIGURE_EIGHT.0, FIGURE_EIGHT.1, 6),
        (2, &[1, 1], 18),
        (2, &[], 36),
    ] {
        let wirtinger = wirtinger_group(&closure(n, word)).unwrap();
        let artin = artin_group(&braid(n, word), &L).unwrap();
        for group in [wirtinger, artin] {
            assert_eq!(
                group.count_symmetric_homomorphisms(3, 1_000_000),
                Ok(expected)
            );
        }
    }
    // Two independent presentations also agree on random closures.
    let mut random = Random(0xfeed_beef_0bad_cafe);
    for case in 0..30 {
        let word = random_word(&mut random, 3, 1 + case % 5);
        let a = wirtinger_group(&closure(3, &word)).unwrap();
        let b = artin_group(&braid(3, &word), &L).unwrap();
        assert_eq!(
            a.count_symmetric_homomorphisms(3, 10_000_000),
            b.count_symmetric_homomorphisms(3, 10_000_000)
        );
    }
}
#[test]
fn artin_action_decides_the_braid_word_problem() {
    let same = |n, a: &[i64], b: &[i64]| braid(n, a).is_equivalent(&braid(n, b), &L).unwrap();
    assert!(same(3, &[1, 2, 1], &[2, 1, 2]));
    assert!(same(3, &[-1, -2, -1], &[-2, -1, -2]));
    assert!(same(3, &[1, 2, -1], &[-2, 1, 2]));
    assert!(same(4, &[1, 3], &[3, 1]));
    assert!(same(2, &[1, -1], &[]));
    assert!(!same(2, &[1, 1], &[]));
    assert!(!same(2, &[1], &[-1]));
    assert!(!same(3, &[1, 2], &[2, 1]));
    assert!(!braid(2, &[]).is_equivalent(&braid(3, &[]), &L).unwrap());
    // The full twist is central.
    let twist = [1, 2, 1, 2, 1, 2];
    let (mut a, mut b) = (twist.to_vec(), vec![2]);
    a.push(2);
    b.extend(twist);
    assert!(same(3, &a, &b));
}
#[test]
fn braids_form_a_braided_category() {
    let block = |a, b| Braid::braiding(a, b, &L).unwrap();
    let one = |n| Braid::identity(&n, &L).unwrap();
    assert_eq!(block(1, 1), braid(2, &[1]));
    assert_eq!(block(0, 3), one(3));
    // Hexagons, up to equality in the braid group.
    let hexagon = block(1, 2)
        .beside(&one(1), &L)
        .unwrap()
        .after(&one(1).beside(&block(1, 2), &L).unwrap(), &L)
        .unwrap();
    assert!(block(2, 2).is_equivalent(&hexagon, &L).unwrap());
    let hexagon = one(1)
        .beside(&block(2, 1), &L)
        .unwrap()
        .after(&block(2, 1).beside(&one(1), &L).unwrap(), &L)
        .unwrap();
    assert!(block(2, 2).is_equivalent(&hexagon, &L).unwrap());
    // Naturality: arrows slide through the braiding.
    let (f, g) = (braid(2, &[1]), braid(3, &[2, -1]));
    let first = block(2, 3).after(&f.beside(&g, &L).unwrap(), &L).unwrap();
    let last = g.beside(&f, &L).unwrap().after(&block(2, 3), &L).unwrap();
    assert!(first.is_equivalent(&last, &L).unwrap());
    let inverse = g.dagger(&L).unwrap();
    assert!(
        inverse
            .after(&g, &L)
            .unwrap()
            .is_equivalent(&one(3), &L)
            .unwrap()
    );
    assert_eq!((g.source(), g.target(), g.strands()), (3, 3, 3));
    assert_eq!(f.after(&g, &L), Err(Error::BoundaryTypeMismatch));
}
#[test]
fn representations_are_monoidal_functors_and_programs_reach_zx() {
    let limits = EvaluationLimits::default();
    let programs = ProgramLimits::default();
    let semantics = ProgramSemantics::default();
    let bell = YangBaxterOperator::bell(programs, &semantics).unwrap();
    // exp(i*pi/4 X(x)Y) = (1 + i X(x)Y)/sqrt(2), written out entry by entry.
    let r = C::inv_sqrt_two();
    let m = r.checked_neg().unwrap();
    let z = C::ZERO;
    let table = [[r, z, z, r], [z, r, m, z], [z, r, r, z], [m, z, z, r]];
    let expected = Matrix::new(2, 2, table.concat(), limits).unwrap();
    assert_eq!(semantics.map(bell.forward()).unwrap(), expected);
    assert_eq!(
        semantics.map(bell.inverse()).unwrap(),
        expected.dagger(&limits).unwrap()
    );
    let to_program = BraidRepresentation::new(bell, programs);
    assert_eq!(to_program.object(&3), Ok(3));
    assert_eq!(semantics.object(&3), Ok(3));
    let kauffman = YangBaxterOperator::kauffman(3, limits).unwrap();
    let to_matrix = BraidRepresentation::new(kauffman, limits);
    let image = to_matrix.map(&braid(2, &[1])).unwrap();
    assert_eq!(&image, to_matrix.operator().forward());

    let mut random = Random(0x55aa_1357_2468_9bdf);
    for length in 0..5 {
        let a = braid(3, &random_word(&mut random, 3, length));
        let b = braid(3, &random_word(&mut random, 3, 4));
        let c = braid(2, &random_word(&mut random, 2, length));
        assert!(preserves_composition(&to_matrix, &a, &b, &L, &limits).unwrap());
        assert!(preserves_tensor(&to_matrix, &a, &c, &L, &limits).unwrap());
        // Braid -> Program is strict on words; Program -> Matrix is semantic.
        assert!(preserves_composition(&to_program, &a, &b, &L, &programs).unwrap());
        let [pa, pb, pc] = [&a, &b, &c].map(|x| to_program.map(x).unwrap());
        assert!(preserves_composition(&semantics, &pa, &pb, &programs, &limits).unwrap());
        assert!(preserves_tensor(&semantics, &pa, &pc, &programs, &limits).unwrap());
    }
    // Equal braids have equal images although their gate words differ.
    let [p, q] = [[1, 2, 1], [2, 1, 2]].map(|w| to_program.map(&braid(3, &w)).unwrap());
    assert_ne!(p, q);
    assert_eq!(semantics.map(&p), semantics.map(&q));
}
#[test]
fn invalid_operators_are_rejected() {
    let limits = EvaluationLimits::default();
    let new = |a: &Matrix, b: &Matrix| {
        YangBaxterOperator::new(a.clone(), b.clone(), &limits, |x, y| Ok(x == y)).map(|_| ())
    };
    let one = Matrix::identity(2, limits).unwrap();
    let small = Matrix::identity(1, limits).unwrap();
    assert_eq!(new(&one, &one), Ok(()));
    assert_eq!(new(&small, &one), Err(Error::BoundaryTypeMismatch));
    assert_eq!(new(&one, &small), Err(Error::BoundaryTypeMismatch));
    let bad = Err(Error::InvalidYangBaxterOperator);
    let doubled = |i: usize| {
        if i.is_multiple_of(5) {
            C::integer(2)
        } else {
            C::ZERO
        }
    };
    let double = Matrix::new(2, 2, (0..16).map(doubled).collect(), limits).unwrap();
    assert_eq!(new(&double, &one), bad);
    // CNOT is its own inverse but does not satisfy the braid relation.
    let mut data = vec![C::ZERO; 16];
    for at in [0, 5, 11, 14] {
        data[at] = C::ONE;
    }
    let cnot = Matrix::new(2, 2, data, limits).unwrap();
    assert_eq!(new(&cnot, &cnot), bad);
    // The same operator is rejected as a gate program, by semantic equality.
    let programs = ProgramLimits::default();
    let semantics = ProgramSemantics::default();
    let gate = Gate::Cnot {
        control: 0,
        target: 1,
    };
    let cnot = Program::new(2, vec![gate], programs).unwrap();
    let operator = YangBaxterOperator::new(cnot.clone(), cnot, &programs, |x, y| {
        Ok(semantics.map(x)? == semantics.map(y)?)
    });
    assert_eq!(operator.map(|_| ()), bad);
}
#[test]
fn free_words_and_presentations_are_checked() {
    let x = FreeWord::generator(0);
    let y = FreeWord::generator(1);
    let xy = x.checked_mul(&y, 2).unwrap();
    assert_eq!(
        x.checked_mul(&y, 1),
        Err(Error::TopologyLimit(Some("max_word")))
    );
    assert!(xy.checked_mul(&xy.inverse(), 0).unwrap().is_identity());
    assert_eq!(
        x.conjugate(&y, 2),
        Err(Error::TopologyLimit(Some("max_word")))
    );
    assert_eq!(x.conjugate(&y, 3).unwrap().letters().len(), 3);
    assert_eq!(x.conjugate(&x, 1), Ok(x.clone()));
    let letter = |inverse| Letter {
        generator: 0,
        inverse,
    };
    assert_eq!(
        FreeWord::new([letter(false), letter(true), letter(false)]),
        x
    );

    assert_eq!(
        Presentation::new(1, vec![y.clone()]),
        Err(Error::InvalidPresentation)
    );
    // x^2 = 1 in S3: the identity and three transpositions.
    let square = x.checked_mul(&x, 2).unwrap();
    let group = Presentation::new(1, vec![square.clone()]).unwrap();
    assert_eq!((group.generators(), group.relators()), (1, &[square][..]));
    // Six assignments, three points, two letters plus one.
    assert_eq!(group.count_symmetric_homomorphisms(3, 54), Ok(4));
    let limit = |name| Err(Error::TopologyLimit(name));
    assert_eq!(
        group.count_symmetric_homomorphisms(3, 53),
        limit(Some("max_work"))
    );
    assert_eq!(
        group.count_symmetric_homomorphisms(100, usize::MAX),
        limit(None)
    );
    assert_eq!(group.count_symmetric_homomorphisms(0, 100), Ok(1));
    let free = |n| Presentation::new(n, vec![]).unwrap();
    assert_eq!(
        free(200).count_symmetric_homomorphisms(3, usize::MAX),
        limit(None)
    );
    assert_eq!(
        free(usize::MAX).count_symmetric_homomorphisms(3, 9),
        limit(None)
    );
}
#[test]
fn laurent_arithmetic_is_exact_and_checked() {
    let a = poly(&[(1, -1), (2, 3)]);
    assert_eq!(a.checked_add(&poly(&[(-1, -1)])), Ok(poly(&[(2, 3)])));
    assert_eq!(a.checked_mul(&a), Ok(poly(&[(1, -2), (4, 2), (4, 6)])));
    assert_eq!(Laurent::monomial(0, 5), Laurent::zero());
    assert_eq!((a.coefficient(3), a.coefficient(0)), (2, 0));
    let overflow = Err(Error::ArithmeticOverflow);
    let max = Laurent::monomial(i128::MAX, 0);
    assert_eq!(max.checked_add(&max), overflow);
    assert_eq!(max.checked_mul(&max), overflow);
    // (M + M x)(1 + x) overflows only when like terms are collected.
    let pair = poly(&[(i128::MAX, 0), (i128::MAX, 1)]);
    assert_eq!(pair.checked_mul(&poly(&[(1, 0), (1, 1)])), overflow);
    let high = Laurent::monomial(1, i64::MAX);
    assert_eq!(high.checked_mul(&high), overflow);
    assert_eq!(high.evaluate_eighth_root(1), Ok(C::omega(7)));
    assert_eq!(
        Laurent::monomial(1, i64::MIN).evaluate_eighth_root(9),
        Ok(C::ONE)
    );
}
#[test]
fn link_codes_are_validated() {
    let crossing = |arcs, positive| LinkCrossing { arcs, positive };
    let new = |crossings: &[LinkCrossing]| LinkDiagram::new(crossings.to_vec(), 0, &L);
    let invalid = Err(Error::InvalidLinkDiagram);
    // One positive kink and its closure construction.
    let kink = new(&[crossing([0, 0, 1, 1], true)]).unwrap();
    assert_eq!(kink, closure(2, &[1]));
    assert_eq!((kink.components(), kink.writhe()), (1, 1));
    // A repeated outgoing arc, an unknown arc, and a repeated incoming arc.
    assert_eq!(new(&[crossing([0, 1, 1, 0], true)]), invalid);
    assert_eq!(new(&[crossing([0, 2, 1, 1], true)]), invalid);
    // Two circles meeting in one crossing need a torus.
    assert_eq!(new(&[crossing([0, 1, 0, 1], true)]), invalid);
    // Components: Hopf link, three-strand identity, and a mixed closure.
    assert_eq!(closure(2, &[1, 1]).components(), 2);
    let circles = closure(3, &[]);
    assert_eq!((circles.components(), circles.free_loops()), (3, 3));
    assert_eq!(closure(3, &[1]).components(), 2);
    let empty = closure(0, &[]);
    assert_eq!(empty.components(), 0);
    assert_eq!(jones_polynomial(&empty, &L), Err(Error::InvalidLinkDiagram));
}
#[test]
fn budgets_are_inclusive_and_typed() {
    let limit = Error::TopologyLimit;
    let defaults = TopologyLimits::default();
    assert!(Braid::new(64, &[1; 4096], &defaults).is_ok());
    assert_eq!(
        Braid::new(65, &[], &defaults),
        Err(limit(Some("max_strands")))
    );
    assert_eq!(
        Braid::new(2, &[1; 4097], &defaults),
        Err(limit(Some("max_crossings")))
    );
    let tight = TopologyLimits {
        max_strands: 3,
        max_crossings: 3,
        max_word: 100,
        max_work: 8 * 13,
    };
    let trefoil = Braid::new(2, TREFOIL.1, &tight).unwrap();
    let link = LinkDiagram::closure(&trefoil, &tight).unwrap();
    assert!(kauffman_bracket(&link, &tight).is_ok());
    let less = TopologyLimits {
        max_work: 8 * 13 - 1,
        max_crossings: 2,
        max_word: 2,
        ..tight
    };
    assert_eq!(kauffman_bracket(&link, &less), Err(limit(Some("max_work"))));
    assert_eq!(
        LinkDiagram::closure(&trefoil, &less),
        Err(limit(Some("max_crossings")))
    );
    assert_eq!(trefoil.artin_action(&less), Err(limit(Some("max_word"))));
    assert_eq!(
        braid(2, &[-1, -1]).artin_action(&less),
        Err(limit(Some("max_word")))
    );
    assert_eq!(artin_group(&trefoil, &less), Err(limit(Some("max_word"))));
    assert_eq!(Braid::new(4, &[], &tight), Err(limit(Some("max_strands"))));
    assert_eq!(
        Braid::new(2, &[1; 4], &tight),
        Err(limit(Some("max_crossings")))
    );
    assert_eq!(
        Braid::braiding(2, 2, &tight),
        Err(limit(Some("max_strands")))
    );
    assert_eq!(Braid::braiding(1, 2, &less).map(|b| b.word().len()), Ok(2));
    for (left, right) in [(usize::MAX, 1), (usize::MAX / 2, 4)] {
        assert_eq!(Braid::braiding(left, right, &L), Err(limit(None)));
    }
    let many = LinkDiagram::new(vec![], 4, &tight);
    assert_eq!(many, Err(limit(Some("max_strands"))));
    let long = closure(2, &[1; 70]);
    assert_eq!(kauffman_bracket(&long, &L), Err(limit(None)));
    for word in [0, 2, -2, i64::MIN] {
        assert_eq!(Braid::new(2, &[word], &L), Err(Error::InvalidBraid));
    }
    // Program semantics keep their own limits.
    let semantics = ProgramSemantics {
        diagram: DiagramLimits { max_vertices: 1 },
        ..Default::default()
    };
    let program = Program::identity(&2, &ProgramLimits::default()).unwrap();
    assert_eq!(
        semantics.map(&program),
        Err(Error::ConstructionLimit(Some("max_vertices")))
    );
}
