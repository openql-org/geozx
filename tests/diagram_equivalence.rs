// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! Comparison of diagrams whose qubits can start or end within them.
#[path = "common/random.rs"]
mod random;
use geozx::{
    Cyclotomic8 as C, Error, EuclideanSpace, EvaluationLimits, GlobalFactor, Graph, Matrix,
    RationalPhase as P,
    circuit::Gate,
    diagram::{DiagramBuilder, DiagramLimits, Operation},
    evaluate,
    simplify::{DecompositionLimits, DiagramEquivalence as Relation, check_diagram_equivalence},
};
use random::Random;

fn check(a: &Graph, b: &Graph) -> Relation {
    check_diagram_equivalence(a, b, DecompositionLimits::default()).unwrap()
}
fn builder(qubits: usize) -> DiagramBuilder {
    let space = EuclideanSpace::new(0);
    let site = space.standard_site().unwrap();
    DiagramBuilder::new(space, vec![site; qubits], DiagramLimits::default()).unwrap()
}
fn finish(builder: DiagramBuilder) -> Graph {
    builder.finish().to_factored_graph().unwrap()
}
fn cnot(control: usize, target: usize) -> Gate {
    Gate::Cnot { control, target }
}
fn turn(qubit: usize, phase: P) -> Gate {
    Gate::ZPhase { qubit, phase }
}
fn phase(n: i128, d: i128) -> P {
    P::new(n, d).unwrap()
}
/// Random gates on two inputs and up to two qubits that start in zero. The last ones end there.
fn random_graph(random: &mut Random, prepared: usize, projected: usize) -> Graph {
    let mut b = builder(2);
    let site = EuclideanSpace::new(0).standard_site().unwrap();
    let mut wires = vec![0, 1];
    for _ in 0..prepared {
        wires.push(b.prepare_zero(site).unwrap());
    }
    for _ in 0..8 {
        let n = wires.len();
        let q = random.below(n);
        let gate = match random.below(3) {
            0 => Gate::H(wires[q]),
            1 => turn(wires[q], phase(1 + random.below(7) as i128, 4)),
            _ => cnot(wires[q], wires[(q + 1 + random.below(n - 1)) % n]),
        };
        b.append(gate).unwrap();
    }
    for _ in 0..projected {
        b.project_zero(wires.pop().unwrap()).unwrap();
    }
    finish(b)
}
/// The relation of two matrices by its definition, from all products of two entries.
fn proportional(a: &Matrix, b: &Matrix) -> bool {
    let (a, b) = (a.data(), b.data());
    let zero = |m: &[C]| m.iter().all(|&x| x == C::ZERO);
    let product = |x: C, y: C| x.checked_mul(y).unwrap();
    let pairs = (0..a.len()).flat_map(|i| (0..a.len()).map(move |j| (i, j)));
    let minors = pairs
        .into_iter()
        .all(|(i, j)| product(a[i], b[j]) == product(a[j], b[i]));
    zero(a) == zero(b) && minors
}
/// Check an answer entry by entry: denominator * A = numerator * factor * B.
fn verify(a: &Graph, b: &Graph) -> Relation {
    let relation = check(a, b);
    let [left, right] = [a, b].map(|g| evaluate(g, EvaluationLimits::default()).unwrap());
    let expected = proportional(&left, &right);
    let holds = |numerator: C, denominator: i128, factor: GlobalFactor| {
        let scale = factor.apply_to_cyclotomic8(numerator).unwrap();
        left.data().iter().zip(right.data()).all(|(x, y)| {
            x.checked_mul(C::integer(denominator)) == y.checked_mul(scale) && denominator > 0
        })
    };
    match relation {
        Relation::Equal => assert_eq!(left, right),
        Relation::Proportional {
            numerator,
            denominator,
            factor,
        } => assert!(holds(numerator, denominator, factor) && left != right),
        Relation::Different => assert!(!expected),
        Relation::Undecided => panic!("all phases are multiples of pi/4"),
    }
    relation
}

#[test]
fn random_diagrams_with_ancillas_agree_with_their_matrices() {
    let mut random = Random(0x6a09_e667_f3bc_c908);
    let mut counts = [0; 3];
    for case in 0..240 {
        let (prepared, projected) = (case % 3, case / 3 % 3);
        let a = random_graph(&mut random, prepared, projected.min(prepared + 1));
        let b = match case % 4 {
            // Another diagram of the same shape.
            0 => random_graph(&mut random, prepared, projected.min(prepared + 1)),
            // The same diagram with another scalar.
            1 | 2 => {
                let mut b = a.clone();
                let entry = || 1 + random.below(3) as i128;
                let scalar: Vec<_> = std::iter::repeat_with(entry).take(2).collect();
                b.multiply_scalar(C::new([scalar[0], scalar[1], 0, 1], 1))
                    .unwrap();
                b
            }
            _ => a.clone(),
        };
        counts[match verify(&a, &b) {
            Relation::Equal => 0,
            Relation::Proportional { .. } => 1,
            _ => 2,
        }] += 1;
        verify(&b, &a);
    }
    assert!(counts.iter().all(|&n| n > 20), "{counts:?}");
}
#[test]
fn ratios_are_exact_and_in_lowest_terms() {
    let one = finish(builder(1));
    let scaled = |scalar: C, factor: GlobalFactor| {
        let mut graph = one.clone();
        graph.multiply_scalar(scalar).unwrap();
        graph.multiply_factor(factor).unwrap();
        graph
    };
    let factor = |sqrt2_power, phase| GlobalFactor { sqrt2_power, phase };
    let ratio = |a, b| match check(a, b) {
        Relation::Proportional {
            numerator,
            denominator,
            factor,
        } => (numerator, denominator, factor),
        other => panic!("{other:?}"),
    };
    let (unit, zero) = (GlobalFactor::ONE, P::ZERO);
    let three = scaled(C::integer(3), unit);
    assert_eq!(ratio(&three, &one), (C::integer(3), 1, unit));
    assert_eq!(ratio(&one, &three), (C::ONE, 3, unit));
    // 6 / 9 = 2 / 3, and the two is a power of the square root.
    let [six, nine] = [6, 9].map(|n| scaled(C::integer(n), unit));
    assert_eq!(ratio(&six, &nine), (C::ONE, 3, factor(2, zero)));
    // 1 / (1 + sqrt(2)) = sqrt(2) - 1, where sqrt(2) = zeta - zeta^3.
    let silver = scaled(C::new([1, 1, 0, -1], 0), unit);
    assert_eq!(ratio(&one, &silver), (C::new([-1, 1, 0, -1], 0), 1, unit));
    // Eighth roots of unity and powers of sqrt(2) are in the factor, with any other phase.
    let turned = scaled(C::omega(3), factor(-5, phase(1, 7)));
    let expected = factor(-5, phase(3, 4).checked_add(phase(1, 7)).unwrap());
    assert_eq!(ratio(&turned, &one), (C::ONE, 1, expected));
    assert_eq!(check(&turned, &turned), Relation::Equal);
    assert_eq!(
        check(
            &scaled(C::omega(1), unit),
            &scaled(C::ONE, factor(0, phase(1, 4)))
        ),
        Relation::Equal
    );
}
#[test]
fn zero_maps_and_single_basis_states_are_distinguished() {
    // Preparing zero, Y, and projecting on zero gives the scalar zero.
    let site = EuclideanSpace::new(0).standard_site().unwrap();
    let mut b = builder(1);
    let q = b.prepare_zero(site).unwrap();
    b.append(Operation::Y(q)).unwrap();
    b.project_zero(q).unwrap();
    let (zero, one) = (finish(b), finish(builder(1)));
    assert_eq!(verify(&zero, &zero), Relation::Equal);
    assert_eq!(verify(&zero, &one), Relation::Different);
    assert_eq!(verify(&one, &zero), Relation::Different);
    // Orthogonal maps, and maps that differ on the state 11 only.
    let mut b = builder(1);
    b.append(Operation::Y(0)).unwrap();
    assert_eq!(verify(&one, &finish(b)), Relation::Different);
    let mut b = builder(2);
    b.append(Operation::Cz(0, 1)).unwrap();
    assert_eq!(verify(&finish(b), &finish(builder(2))), Relation::Different);
}
/// Fan-out of one qubit to `n` qubits that start in zero, along a line or from the first.
fn fan_out(n: usize, line: bool, angle: P) -> Graph {
    let site = EuclideanSpace::new(0).standard_site().unwrap();
    let mut b = builder(1);
    b.append(turn(0, angle)).unwrap();
    let mut last = 0;
    for _ in 1..n {
        let next = b.prepare_zero(site).unwrap();
        b.append(cnot(if line { last } else { 0 }, next)).unwrap();
        last = next;
    }
    finish(b)
}
#[test]
fn wide_diagrams_need_no_matrix() {
    let quarter = phase(1, 4);
    let n = 150;
    let star = fan_out(n, false, quarter);
    assert_eq!(check(&star, &fan_out(n, true, quarter)), Relation::Equal);
    assert_eq!(
        check(&star, &fan_out(n, true, phase(3, 4))),
        Relation::Different
    );
    // AND of four qubits with a ladder of ancillas, twice, is the identity.
    let controls: Vec<_> = (0..4).collect();
    let and = Operation::ControlledX {
        controls,
        target: 4,
    };
    let mut b = builder(5);
    b.append(and.clone()).unwrap();
    let single = finish(b.clone());
    b.append(and).unwrap();
    assert_eq!(check(&finish(b), &finish(builder(5))), Relation::Equal);
    assert_eq!(check(&single, &finish(builder(5))), Relation::Different);
}
#[test]
fn undecided_phases_limits_and_shapes_are_typed() {
    // Equal phases cancel for any angle; other angles leave the traces undecided.
    let [seventh, fifth] = [phase(1, 7), phase(1, 5)].map(|p| fan_out(3, true, p));
    assert_eq!(check(&seventh, &seventh), Relation::Equal);
    assert_eq!(check(&seventh, &fifth), Relation::Undecided);
    let limited = |max_terms, max_work| {
        let limits = DecompositionLimits {
            max_terms,
            max_work,
        };
        check_diagram_equivalence(&seventh, &seventh, limits)
    };
    assert_eq!(limited(1, 10_000), Ok(Relation::Equal));
    let terms = Error::EvaluationLimit(Some("max_terms"));
    assert_eq!(limited(0, 10_000), Err(terms));
    assert_eq!(limited(1, 5), Err(Error::GraphLikeLimit(Some("max_work"))));
    let (one, two) = (finish(builder(1)), finish(builder(2)));
    let result = check_diagram_equivalence(&one, &two, DecompositionLimits::default());
    assert_eq!(result, Err(Error::BoundaryTypeMismatch));
}
