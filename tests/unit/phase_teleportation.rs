// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::*;
#[test]
fn redistribution_drops_unused_phases_and_keeps_signed_sums() {
    let p = |n, d| P::new(n, d).unwrap();
    let old = BTreeMap::from([(1, p(1, 5)), (4, p(1, 7)), (6, p(1, 3))]);
    let tag = |source, negated| Tag { source, negated };
    let groups = PhaseGroups {
        // The diagram depends on -a1 + a4 and not on a6.
        fixed: vec![vec![tag(4, false), tag(1, true)], vec![]],
        unused: vec![tag(6, false)],
        global: BTreeMap::from([(1, 2)]),
    };
    let (new, global) = redistribute(&old, &groups).unwrap();
    // a1' = 1/5 - 1/7 gives -a1' = -1/5 + 1/7; the global phase is 2 (a1 - a1').
    let expected = [(1, p(2, 35)), (4, P::ZERO), (6, P::ZERO)];
    assert_eq!((new, global), (BTreeMap::from(expected), p(2, 7)));
    let overflow = times(p(2, 3), i128::MAX);
    assert_eq!(overflow, Err(crate::Error::ArithmeticOverflow));
}
