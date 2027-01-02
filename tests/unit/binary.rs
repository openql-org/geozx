// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use super::*;
#[test]
fn submatrix_preserves_selection_order_and_rejects_out_of_bounds() {
    let limits = RankLimits::default();
    let matrix = BinaryMatrix::new(2, 3, vec![1, 0, 1, 0, 1, 0], limits).unwrap();
    let selected = matrix.submatrix(&[1, 0], &[2, 0], limits).unwrap();
    assert_eq!(selected.data(), &[0, 0, 1, 1]);
    assert_eq!(selected.rank(limits), Ok(1));
    assert_eq!(matrix.submatrix(&[2], &[0], limits), Err(Error::InvalidCut));
    assert_eq!(matrix.submatrix(&[0], &[3], limits), Err(Error::InvalidCut));
    assert_eq!(
        matrix.submatrix(
            &[0, 1],
            &[0, 1],
            RankLimits {
                max_entries: 0,
                ..limits
            }
        ),
        Err(Error::RankLimit(Some("max_entries")))
    );
}
