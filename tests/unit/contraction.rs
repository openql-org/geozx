// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use super::*;
#[test]
fn factor_construction_propagates_budget_and_exact_arithmetic_failures() {
    let mut budget = Budget {
        remaining: 0,
        max_entries: 16,
    };
    let z = Template {
        legs: vec![0],
        weight: Weight::Z(C::ONE),
    };
    assert!(matches!(
        instantiate(&z, &[None], &mut budget),
        Err(Error::EvaluationLimit(Some("max_work")))
    ));
    let mut budget = Budget {
        remaining: 100,
        max_entries: 16,
    };
    let x = Template {
        legs: vec![0],
        weight: Weight::X(C::ONE, C::integer(i128::MAX)),
    };
    assert!(matches!(
        instantiate(&x, &[None], &mut budget),
        Err(Error::ArithmeticOverflow)
    ));
    let mut budget = Budget {
        remaining: 100,
        max_entries: 16,
    };
    let x = Template {
        legs: vec![0],
        weight: Weight::X(C::integer(i128::MAX), C::ONE),
    };
    assert!(matches!(
        instantiate(&x, &[None], &mut budget),
        Err(Error::ArithmeticOverflow)
    ));
    let mut budget = Budget {
        remaining: 100,
        max_entries: 16,
    };
    let z = instantiate(&z, &[None], &mut budget).unwrap();
    assert_eq!(z.data, vec![C::ONE, C::ONE]);
}
#[test]
fn eliminating_a_free_index_counts_its_dimension_and_checks_work() {
    let mut budget = Budget {
        remaining: 1,
        max_entries: 16,
    };
    assert!(matches!(
        eliminate::<C>(&mut vec![], 0, &mut budget),
        Err(Error::EvaluationLimit(Some("max_work")))
    ));
    let mut budget = Budget {
        remaining: 100,
        max_entries: 16,
    };
    let mut factors: Vec<Factor<C>> = vec![];
    eliminate(&mut factors, 0, &mut budget).unwrap();
    assert_eq!(factors[0].data, vec![C::integer(2)]);
}

#[test]
fn factor_size_and_work_limits_accept_the_exact_boundary() {
    let mut budget = Budget {
        remaining: 5,
        max_entries: 4,
    };
    assert_eq!(budget.size(2), Ok(4));
    assert_eq!(
        budget.size(3),
        Err(Error::EvaluationLimit(Some("max_entries")))
    );
    budget.charge(5).unwrap();
    assert_eq!(budget.remaining, 0);
    budget.charge(0).unwrap();
    assert_eq!(
        budget.charge(1),
        Err(Error::EvaluationLimit(Some("max_work")))
    );
    budget.max_entries = 3;
    assert_eq!(
        budget.size(2),
        Err(Error::EvaluationLimit(Some("max_entries")))
    );
}
