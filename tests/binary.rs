// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{BinaryMatrix, Error, RankLimits};

fn matrix(rows: usize, columns: usize, data: Vec<u8>) -> BinaryMatrix {
    BinaryMatrix::new(rows, columns, data, RankLimits::default()).unwrap()
}
fn span_dimension(rows: usize, columns: usize, data: &[u8]) -> usize {
    let mut span = std::collections::BTreeSet::new();
    for mask in 0..1usize << rows {
        let mut value = 0usize;
        for row in 0..rows {
            if mask & (1 << row) != 0 {
                for col in 0..columns {
                    value ^= (data[row * columns + col] as usize) << col;
                }
            }
        }
        span.insert(value);
    }
    span.len().ilog2() as usize
}
#[test]
fn elimination_matches_exhaustive_row_span_enumeration() {
    for rows in 0..=3 {
        for cols in 0..=3 {
            for bits in 0..1usize << (rows * cols) {
                let data: Vec<_> = (0..rows * cols).map(|j| ((bits >> j) & 1) as u8).collect();
                assert_eq!(
                    matrix(rows, cols, data.clone())
                        .rank(RankLimits::default())
                        .unwrap(),
                    span_dimension(rows, cols, &data)
                );
            }
        }
    }
}
#[test]
fn row_swaps_dependent_rows_and_rectangular_shapes_are_exact() {
    let m = matrix(3, 4, vec![0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1]);
    assert_eq!(m.rows(), 3);
    assert_eq!(m.columns(), 4);
    assert_eq!(m.data(), &[0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1]);
    assert_eq!(m.get(2, 3), Some(1));
    assert_eq!(m.get(3, 0), None);
    assert_eq!(m.get(0, 4), None);
    assert_eq!(m.rank(RankLimits::default()), Ok(2));
    assert_eq!(
        matrix(0, usize::MAX, vec![]).rank(RankLimits::default()),
        Ok(0)
    );
    assert_eq!(
        matrix(usize::MAX, 0, vec![]).rank(RankLimits::default()),
        Ok(0)
    );
}
#[test]
fn invalid_bits_shapes_and_budgets_are_typed_errors() {
    let l = RankLimits::default();
    assert_eq!(
        BinaryMatrix::new(1, 1, vec![2], l),
        Err(Error::InvalidBinaryMatrix)
    );
    assert_eq!(
        BinaryMatrix::new(2, 2, vec![0], l),
        Err(Error::ShapeMismatch)
    );
    assert_eq!(
        BinaryMatrix::new(usize::MAX, 2, vec![], l),
        Err(Error::RankLimit(None))
    );
    assert_eq!(
        BinaryMatrix::new(
            2,
            2,
            vec![0; 4],
            RankLimits {
                max_entries: 3,
                ..l
            }
        ),
        Err(Error::RankLimit(Some("max_entries")))
    );
    let m = matrix(2, 2, vec![1, 0, 0, 1]);
    assert_eq!(
        m.rank(RankLimits {
            max_entries: 3,
            ..l
        }),
        Err(Error::RankLimit(Some("max_entries")))
    );
    assert_eq!(
        m.rank(RankLimits { max_work: 0, ..l }),
        Err(Error::RankLimit(Some("max_work")))
    );
}
