// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
//! The angle axioms and the minimal rulesets.
#[path = "common/axioms.rs"]
mod axioms;
use axioms::{Generator, Phase, limits, network, phase, sides, x, z};
use geozx::{
    numeric::evaluate_complex,
    rewrite::{Verification, axiom::*},
    *,
};
use std::f64::consts::PI;

const ZERO: Phase = Phase::ZERO;
const WORK: usize = 1_000_000;
fn right_side(axiom: Axiom) -> ([Phase; 3], Phase) {
    match axiom {
        Axiom::EulerZxz { beta, gamma, .. } | Axiom::EulerZhz { beta, gamma, .. } => (beta, gamma),
        _ => unreachable!(),
    }
}
fn assert_close(axiom: Axiom) {
    let [a, b] = sides(axiom).map(|g| evaluate_complex(&g, limits()).unwrap());
    for (a, b) in a.data().iter().zip(b.data()) {
        assert!((a.re - b.re).hypot(a.im - b.im) < 1e-12, "{axiom:?}");
    }
}

#[test]
fn euler_phases_have_the_values_known_by_hand() {
    // H = exp(-i pi/4) X(pi/2) Z(pi/2) X(pi/2), and three quarter turns in either color.
    let half = [phase(1, 2); 3];
    let h = Axiom::euler_zhz([ZERO; 2]).unwrap();
    assert_eq!(right_side(h), (half, phase(-1, 4)));
    let turns = Axiom::euler_zxz(half).unwrap();
    assert_eq!(right_side(turns), (half, ZERO));
    // One Z phase, and one X phase, which the formula divides into two equal ones.
    let z = Axiom::euler_zxz([phase(1, 7), ZERO, phase(3, 5)]).unwrap();
    assert_eq!(right_side(z), ([ZERO, phase(26, 35), ZERO], ZERO));
    let x = Axiom::euler_zxz([ZERO, phase(1, 4), ZERO]).unwrap();
    assert_eq!(right_side(x), ([phase(1, 8), ZERO, phase(1, 8)], ZERO));
    // These and the cases with a zero entry of H M H are compared as complex matrices.
    for axiom in [
        z,
        x,
        Axiom::euler_zxz([phase(1, 9), phase(1, 1), phase(-1, 9)]).unwrap(),
        Axiom::euler_zxz([phase(2, 9), phase(1, 1), phase(1, 5)]).unwrap(),
        Axiom::euler_zhz([phase(1, 2), phase(1, 2)]).unwrap(),
        Axiom::euler_zhz([phase(3, 7), phase(1, 1)]).unwrap(),
    ] {
        assert_close(axiom);
    }
}
#[test]
fn euler_exchange_succeeds_exactly_for_rational_solutions() {
    // cos(b2/2) and sin(b2/2) are the moduli of the entries of H M H for the left side M,
    // and the arguments of entries determine the outer phases. All rational solutions for
    // multiples of pi/12 have denominators dividing 72.
    let rational = |angle: f64| {
        let steps = angle / PI * 72.;
        (steps - steps.round()).abs() < 1e-7
    };
    let expected = |m: [[f64; 2]; 4]| {
        let entry = |signs: [f64; 4]| {
            let sum = |k: usize| m.iter().zip(signs).map(|(e, s)| e[k] * s).sum::<f64>() / 2.;
            [sum(0), sum(1)]
        };
        let modulus = |e: [f64; 2]| e[0].hypot(e[1]);
        let argument = |e: [f64; 2]| e[1].atan2(e[0]);
        // Rows are outputs: entries 00, 01, 10, 11.
        let [a, b, c, d] = [
            [1.; 4],
            [1., -1., 1., -1.],
            [1., 1., -1., -1.],
            [1., -1., -1., 1.],
        ]
        .map(entry);
        let middle = rational(2. * modulus(b).atan2(modulus(a)));
        let same = modulus(a) < 1e-9 || rational((argument(d) - argument(a)) / 2.);
        let opposite = modulus(b) < 1e-9 || rational((argument(b) - argument(c)) / 2.);
        middle && same && opposite
    };
    let values = |g: &Graph| {
        let m = evaluate_complex(g, limits()).unwrap();
        [0, 1, 2, 3].map(|k| [m.data()[k].re, m.data()[k].im])
    };
    let p = |n| phase(n, 12);
    let mut counts = [0; 2];
    let mut check = |left: Graph, found: Result<Axiom>| {
        let found = match found {
            Ok(axiom) => {
                assert_eq!(sides(axiom)[0], left);
                assert_close(axiom);
                true
            }
            Err(error) => {
                assert_eq!(error, Error::UnsupportedPhase);
                false
            }
        };
        assert_eq!(expected(values(&left)), found);
        counts[found as usize] += 1;
    };
    for a in 0..24 {
        for b in 0..24 {
            let line = |middle| chain(&[z(p(a)), middle, z(p(b))]);
            check(line(HADAMARD), Axiom::euler_zhz([p(a), p(b)]));
            for m in (0..24).step_by(3) {
                let found = Axiom::euler_zxz([p(a), p(m), p(b)]);
                check(line((NodeKind::XSpider, Some(p(m)))), found);
            }
        }
    }
    assert!(counts.iter().all(|&c| c > 100), "{counts:?}");
}
#[test]
fn euler_equations_are_decided_exactly() {
    let alpha = [phase(1, 7), ZERO, phase(1, 7)];
    let good = Axiom::euler_zxz(alpha).unwrap();
    let (beta, gamma) = right_side(good);
    let wrong = |beta, gamma| {
        let axiom = Axiom::EulerZxz { alpha, beta, gamma };
        assert_eq!(axiom.equation(), Err(Error::SemanticMismatch));
        assert_eq!(
            Ruleset::Minimal.contains(axiom.into()),
            Err(Error::SemanticMismatch)
        );
    };
    // The difference 2 pi / 10^8 is far below any useful numerical tolerance.
    let tiny = phase(1, 100_000_000);
    wrong(beta, gamma.checked_add(tiny).unwrap());
    wrong([tiny, beta[1], beta[2]], gamma);
    wrong([beta[0], beta[1], phase(1, 7)], gamma);
    let alpha = [ZERO; 2];
    let axiom = Axiom::EulerZhz {
        alpha,
        beta: [phase(1, 2); 3],
        gamma: ZERO,
    };
    assert_eq!(axiom.equation(), Err(Error::SemanticMismatch));
    // The phases pi/4 on both sides of X(pi/4) give cos(b2) = (2 - sqrt(2))/4. Twice this
    // number is not an algebraic integer, so b2 is not a rational multiple of pi.
    let quarters = Axiom::euler_zxz([phase(1, 4); 3]);
    assert_eq!(quarters, Err(Error::UnsupportedPhase));
    // Orders of roots of unity are bounded, by one denominator or by a common multiple.
    for alpha in [
        [phase(1, 1 << 40), ZERO, ZERO],
        [phase(1, 1009), ZERO, phase(1, 1013)],
    ] {
        assert_eq!(Axiom::euler_zxz(alpha), Err(Error::EvaluationLimit(None)));
    }
    let explicit = Axiom::EulerZxz {
        alpha: [phase(1, 65_537), ZERO, phase(1, 65_539)],
        beta: [ZERO; 3],
        gamma: ZERO,
    };
    assert_eq!(explicit.equation(), Err(Error::EvaluationLimit(None)));
}
#[test]
fn angle_axioms_replace_subdiagrams_in_both_directions() {
    let axioms = [
        Axiom::euler_zxz([phase(1, 4), phase(1, 1), phase(1, 2)]).unwrap(),
        Axiom::euler_zxz([phase(1, 2), phase(3, 2), phase(1, 1)]).unwrap(),
        Axiom::euler_zhz([phase(1, 2), ZERO]).unwrap(),
        Axiom::Iv { alpha: phase(3, 4) },
    ];
    for axiom in axioms {
        let step = AxiomStep::from(axiom);
        for step in [step, step.swap_colors()] {
            let [left, right] = step.sides().unwrap();
            let value = evaluate(&left, limits()).unwrap();
            assert_eq!(evaluate(&right, limits()).unwrap(), value, "{step:?}");
            for step in [step, step.reversed()] {
                let [mut graph, target] = step.sides().unwrap();
                let at = find_occurrences(&graph, step, 1, WORK).unwrap().remove(0);
                apply(&mut graph, step, &at, Verification::default()).unwrap();
                assert!(same_diagram(&graph, &target, WORK).unwrap());
            }
        }
    }
    let names = axioms.map(Axiom::name);
    assert_eq!(names, ["EU-ZXZ", "EU-ZXZ", "EU-ZHZ", "IV"]);
    // The inverse scalar holds for each phase, here one outside the exact ring.
    let one = evaluate_complex(&sides(Axiom::Iv { alpha: phase(2, 7) })[0], limits()).unwrap();
    assert!((one.data()[0].re - 1.).hypot(one.data()[0].im) < 1e-12);
}

const HADAMARD: Generator = (NodeKind::Hadamard, None);
fn chain(nodes: &[Generator]) -> Graph {
    let edges: Vec<_> = (1..nodes.len()).map(|k| [k - 1, k]).collect();
    network(nodes, &edges, [&[0], &[nodes.len() - 1]])
}

#[test]
fn rulesets_accept_only_their_axioms() {
    use Ruleset::*;
    let quarter = phase(1, 4);
    let s1 = Axiom::S1 {
        alpha: quarter,
        beta: quarter,
        legs: [1, 1],
        wires: 1,
    };
    let h = Axiom::H {
        alpha: quarter,
        legs: 2,
    };
    let c = Axiom::C {
        alpha: quarter,
        beta: ZERO,
        gamma: quarter,
    };
    let zxz = Axiom::euler_zxz([phase(1, 2); 3]).unwrap();
    let zhz = Axiom::euler_zhz([ZERO; 2]).unwrap();
    let iv = Axiom::Iv { alpha: ZERO };
    let table = [
        (s1, [true, true, true]),
        (Axiom::S2, [true, true, true]),
        (Axiom::S3, [true, false, false]),
        (Axiom::E, [true, true, false]),
        (Axiom::B1, [true, true, true]),
        (Axiom::B2, [true, true, true]),
        (Axiom::K { alpha: quarter }, [true, false, false]),
        (Axiom::Sup { alpha: quarter }, [true, false, false]),
        (Axiom::Eu, [true, true, false]),
        (h, [true, true, true]),
        (c, [true, false, false]),
        (Axiom::Bw, [true, false, false]),
        (zxz, [false, true, false]),
        (zhz, [false, false, true]),
        (iv, [false, false, true]),
    ];
    for (axiom, expected) in table {
        let step = AxiomStep::from(axiom);
        for (set, member) in [CliffordT, Minimal, MinimalHadamard]
            .into_iter()
            .zip(expected)
        {
            assert_eq!(set.contains(step), Ok(member), "{set:?} {axiom:?}");
            assert_eq!(set.contains(step.reversed()), Ok(member));
            let swapped = member && set == CliffordT;
            assert_eq!(set.contains(step.swap_colors()), Ok(swapped));
        }
    }
    // Phases outside the fragment, and an Euler exchange with the other solution, which is
    // an exact equation but not the one of the formula.
    let fine = Axiom::H {
        alpha: phase(1, 8),
        legs: 1,
    };
    assert_eq!(CliffordT.contains(fine.into()), Ok(false));
    assert_eq!(Minimal.contains(fine.into()), Ok(true));
    let (half, back) = (phase(1, 2), phase(3, 2));
    let other = Axiom::EulerZxz {
        alpha: [half; 3],
        beta: [back; 3],
        gamma: half,
    };
    assert_close(other);
    assert_eq!(Minimal.contains(other.into()), Ok(false));
    // The formula depends on the real angles behind the phases only if a number in it is
    // zero: here -pi/2 and 3 pi/2 give two right sides, and both are axioms.
    for (beta, gamma) in [
        ([phase(3, 4), phase(1, 1), phase(-3, 4)], phase(1, 1)),
        ([phase(-1, 4), phase(1, 1), phase(1, 4)], ZERO),
    ] {
        let axiom = Axiom::EulerZhz {
            alpha: [half, back],
            beta,
            gamma,
        };
        assert_eq!(MinimalHadamard.contains(axiom.into()), Ok(true));
    }
}
#[test]
fn a_red_identity_between_hadamards_is_derived_in_the_minimal_ruleset() {
    let start = chain(&[HADAMARD, x(ZERO), HADAMARD]);
    let mut proof = Derivation::new(&start).unwrap();
    let color = Axiom::H {
        alpha: ZERO,
        legs: 2,
    };
    for axiom in [color, Axiom::S2] {
        let step = AxiomStep::from(axiom);
        let at = find_occurrences(proof.current(), step, 1, WORK).unwrap();
        proof.step(step, &at[0], Verification::default()).unwrap();
    }
    let mut wire = Graph::default();
    let site = wire.space().standard_site().unwrap();
    let ends = [(); 2].map(|()| wire.add_node(NodeKind::Boundary, site, None).unwrap());
    wire.add_edge(ends[0], ends[1], EdgeKind::Plain).unwrap();
    wire.set_boundaries(vec![ends[0]], vec![ends[1]]).unwrap();
    let check = Verification::NotRequested;
    assert_eq!(proof.proves(&wire, check, WORK), Ok(true));
    for set in [
        Ruleset::Minimal,
        Ruleset::MinimalHadamard,
        Ruleset::CliffordT,
    ] {
        assert_eq!(proof.uses_only(set), Ok(true));
    }
    // A red identity is not an axiom of the minimal sets.
    let red = AxiomStep::from(Axiom::S2).swap_colors().reversed();
    let at = find_occurrences(proof.current(), red, 1, WORK).unwrap();
    proof.step(red, &at[0], check).unwrap();
    assert_eq!(proof.uses_only(Ruleset::Minimal), Ok(false));
    assert_eq!(proof.uses_only(Ruleset::CliffordT), Ok(true));
}
#[test]
fn the_triangle_and_its_scalar_rules_are_exact_diagrams() {
    // The triangle [[1, 1], [0, 1]] is a generator of other complete calculi; here it is a
    // Z copy, two X spiders with leaves -pi/4 and pi/4 and the same phases below, and X(0).
    let (minus, plus) = (z(phase(-1, 4)), z(phase(1, 4)));
    let red = x(ZERO);
    let nodes = [
        z(ZERO),
        red,
        minus,
        minus,
        red,
        plus,
        plus,
        red,
        red,
        z(ZERO),
    ];
    let edges = [
        [0, 1],
        [1, 2],
        [1, 3],
        [3, 7],
        [0, 4],
        [4, 5],
        [4, 6],
        [6, 7],
        [8, 9],
    ];
    let triangle = network(&nodes, &edges, [&[0], &[7]]);
    let (zero, one) = (Cyclotomic8::ZERO, Cyclotomic8::ONE);
    let value = evaluate(&triangle, limits()).unwrap();
    assert_eq!(value.data(), [one, one, zero, one]);
    // Another empty diagram for the fragment: 1/sqrt(2) times Z(pi/4) - X(pi) - Z(-pi/4).
    let nodes = [z(ZERO), red, plus, x(phase(1, 1)), minus];
    let edges = [[0, 1], [0, 1], [0, 1], [2, 3], [3, 4]];
    let empty = network(&nodes, &edges, [&[], &[]]);
    assert_eq!(evaluate(&empty, limits()).unwrap().data(), [one]);
}
