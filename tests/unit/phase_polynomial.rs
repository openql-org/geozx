// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::*;
use crate::algebra::random::Random;

/// The sum on one input, from the definition of parity.
fn value(phases: &Phases, input: u64) -> P {
    phases.iter().fold(P::ZERO, |sum, (parity, &phase)| {
        let odd = (parity[0] & input).count_ones() % 2 == 1;
        sum.checked_add(if odd { phase } else { P::ZERO }).unwrap()
    })
}
#[test]
fn polynomial_equality_agrees_with_values_on_every_input() {
    let mut random = Random(77);
    let mut equal_pairs = 0;
    for case in 0..200 {
        let mut phases = Phases::new();
        for _ in 0..8 {
            let phase = P::new(random.below(8) as i128, 4).unwrap();
            phases.insert(vec![1 + random.below(15) as u64], phase);
        }
        let (mut other, complete) = reduce(&phases, 4, &mut Budget(1 << 20)).unwrap();
        assert!(complete);
        assert!(equal(&phases, &other, 4).unwrap());
        // Clifford and T changes on a random parity.
        if case % 2 == 0 {
            let entry = other.entry(vec![1 + random.below(15) as u64]).or_default();
            let change = P::new(random.below(8) as i128, 4).unwrap();
            *entry = entry.checked_add(change).unwrap();
        }
        let same = (0..16).all(|x| value(&phases, x) == value(&other, x));
        assert_eq!(equal(&phases, &other, 4).unwrap(), same);
        equal_pairs += usize::from(same);
    }
    assert!((100..200).contains(&equal_pairs));
    // Without work, the phases stay as they are at both stages of the search.
    let phases = Phases::from([(vec![3], P::new(1, 4).unwrap())]);
    for work in [0, 6] {
        let (same, complete) = reduce(&phases, 1 + 1, &mut Budget(work)).unwrap();
        assert_eq!((same, complete), (phases.clone(), false));
    }
    // All parities of four bits: 140 units bound the expansion and 225 the pairs, so
    // the budget ends during the first step.
    let quarter = P::new(1, 4).unwrap();
    let all: Phases = (1..16).map(|bits| (vec![bits], quarter)).collect();
    let (partial, complete) = reduce(&all, 4, &mut Budget(370)).unwrap();
    assert!(!complete);
    assert!(equal(&all, &partial, 4).unwrap());
    let (empty, complete) = reduce(&all, 4, &mut Budget(1 << 20)).unwrap();
    assert!(complete && empty.is_empty());
    // CCZ is pi times abc: only its cubic coefficient differs from the identity.
    let sign = |bits: u64| if bits.count_ones() % 2 == 1 { 1 } else { -1 };
    let phase = |bits| P::new(sign(bits), 4).unwrap();
    let ccz: Phases = (1..8).map(|bits| (vec![bits], phase(bits))).collect();
    let values: Vec<_> = (0..8).map(|x| value(&ccz, x)).collect();
    assert_eq!(values[..7], [P::ZERO; 7]);
    assert_eq!(values[7], P::new(1, 1).unwrap());
    assert!(!equal(&ccz, &Phases::new(), 3).unwrap());
    let third = Phases::from([(vec![1], P::new(1, 3).unwrap())]);
    assert!(!equal(&third, &Phases::new(), 1).unwrap());
    assert!(equal(&third, &third, 1).unwrap());
}
#[test]
fn synthesis_stops_at_every_budget_below_its_cost() {
    let quarter = P::new(1, 4).unwrap();
    let phases: Phases = (1..16).map(|bits| (vec![bits], quarter)).collect();
    // An invertible map that needs a pivot below the diagonal.
    let map: Vec<Bits> = [0b0010, 0b0001, 0b1100, 0b1000]
        .map(|row| vec![row])
        .to_vec();
    let run = |work| synthesize(&phases, map.clone(), &mut Budget(work));
    let cost = (0..10_000).find(|&work| run(work).is_some()).unwrap();
    assert!((0..cost).all(|work| run(work).is_none()));
    let gates = run(cost).unwrap();
    // Follow every parity through the gates.
    let mut rows: Vec<u64> = (0..4).map(|q| 1 << q).collect();
    let mut found = Phases::new();
    for gate in gates {
        match gate {
            Gate::Cnot { control, target } => rows[target] ^= rows[control],
            Gate::ZPhase { qubit, phase } => {
                assert_eq!(found.insert(vec![rows[qubit]], phase), None);
            }
            _ => unreachable!(),
        }
    }
    assert_eq!(found, phases);
    assert!(
        rows.iter()
            .zip(&map)
            .all(|(row, expected)| *row == expected[0])
    );
}
