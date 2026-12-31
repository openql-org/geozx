// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::*;
#[test]
fn unavailable_local_lowering_never_acquires_a_fictitious_cost() {
    let map = WeightedCouplingMap::new_directed(3, &[(0, 1, 2)], 1, Default::default()).unwrap();
    assert_eq!(map.cnot_plan(0, 2), Err(Error::NoRoute));
    assert_eq!(map.swap_plan(0, 2), Err(Error::NoRoute));
    assert_eq!(map.cnot_plan(0, 1), Ok((2, false)));
    assert_eq!(map.cnot_plan(1, 0), Ok((6, true)));
    assert_eq!(map.swap_plan(0, 1), Ok((10, false)));
}

#[test]
fn logical_costs_distinguish_native_reverse_and_cheaper_repeated_swap_direction() {
    let map = WeightedCouplingMap::new_directed(2, &[(0, 1, 10), (1, 0, 1)], 1, Default::default())
        .unwrap();
    assert_eq!(map.cnot_plan(0, 1), Ok((5, true)));
    assert_eq!(map.swap_plan(0, 1), Ok((7, true)));
    let symmetric = WeightedCouplingMap::new(2, &[(0, 1, 2)], 1, Default::default()).unwrap();
    assert_eq!(symmetric.logical_cnot_cost(0, 1), Ok(2));
}
