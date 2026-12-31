// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::*;
#[test]
fn focusing_symmetric_difference_cancels_overlapping_corrections() {
    let mut set = [NodeId(1), NodeId(2)].into_iter().collect();
    xor_set(&mut set, &[NodeId(2), NodeId(3)].into_iter().collect());
    assert_eq!(set, [NodeId(1), NodeId(3)].into_iter().collect());
    xor_set(&mut set, &[NodeId(1), NodeId(3)].into_iter().collect());
    assert!(set.is_empty());
}
