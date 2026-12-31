// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
//! Compare specialized formulas with explicitly expanded state coefficients over Q.
use geozx::spectrum::CutState;
use geozx::{BinaryMatrix, Error, RankLimits};

fn integer_rank(mut a: Vec<i128>, rows: usize, cols: usize) -> usize {
    let mut rank = 0;
    for col in 0..cols {
        let Some(pivot) = (rank..rows).find(|&r| a[r * cols + col] != 0) else {
            continue;
        };
        for c in 0..cols {
            a.swap(rank * cols + c, pivot * cols + c);
        }
        let p = a[rank * cols + col];
        for row in rank + 1..rows {
            let factor = a[row * cols + col];
            if factor != 0 {
                for c in col..cols {
                    a[row * cols + c] = p * a[row * cols + c] - factor * a[rank * cols + c];
                }
            }
        }
        rank += 1;
        if rank == rows {
            break;
        }
    }
    rank
}
fn verify_all_cuts(state: &CutState, amplitudes: &[i128]) {
    let n = state.factors();
    assert_eq!(amplitudes.len(), 1 << n);
    for mask in 0usize..1 << n {
        let side: Vec<_> = (0..n).map(|j| mask & (1 << j) != 0).collect();
        let rows = 1usize << mask.count_ones();
        let cols = (1usize << n) / rows;
        let mut flat = vec![0; rows * cols];
        for (basis, &value) in amplitudes.iter().enumerate() {
            let mut r = 0;
            let mut c = 0;
            for (j, &in_a) in side.iter().enumerate() {
                if in_a {
                    r = (r << 1) | ((basis >> j) & 1);
                } else {
                    c = (c << 1) | ((basis >> j) & 1);
                }
            }
            flat[r * cols + c] = value;
        }
        let reference = integer_rank(flat, rows, cols);
        let specialized = state.log2_cut_rank(&side, RankLimits::default()).unwrap();
        assert_eq!(
            reference,
            1usize << specialized,
            "cut {mask} of {n} factors"
        );
    }
}
#[test]
fn every_simple_graph_through_four_qubits_agrees_with_exact_amplitude_flattenings() {
    let limits = RankLimits::default();
    for n in 0usize..=4 {
        let edges: Vec<_> = (0..n)
            .flat_map(|a| (a + 1..n).map(move |b| (a, b)))
            .collect();
        for graph_mask in 0usize..1 << edges.len() {
            let selected: Vec<_> = edges
                .iter()
                .enumerate()
                .filter_map(|(j, &e)| (graph_mask & (1 << j) != 0).then_some(e))
                .collect();
            let mut adjacency = vec![0; n * n];
            for &(a, b) in &selected {
                adjacency[a * n + b] = 1;
                adjacency[b * n + a] = 1;
            }
            let state =
                CutState::graph_state(BinaryMatrix::new(n, n, adjacency, limits).unwrap(), limits)
                    .unwrap();
            let amplitudes: Vec<_> = (0..1usize << n)
                .map(|basis| {
                    let parity = selected
                        .iter()
                        .filter(|&&(a, b)| basis & (1 << a) != 0 && basis & (1 << b) != 0)
                        .count()
                        % 2;
                    if parity == 0 { 1 } else { -1 }
                })
                .collect();
            verify_all_cuts(&state, &amplitudes);
        }
    }
}
#[test]
fn small_css_support_states_agree_with_exact_integer_flattenings() {
    let limits = RankLimits::default();
    for n in 0usize..=4 {
        for h in 0..=n.min(2) {
            for bits in 0usize..1 << (n * h) {
                let data: Vec<_> = (0..n * h).map(|j| ((bits >> j) & 1) as u8).collect();
                let mut words = std::collections::BTreeSet::new();
                for x in 0usize..1 << h {
                    let mut word = 0;
                    for c in 0..n {
                        let mut bit = 0;
                        for row in 0..h {
                            if x & (1 << row) != 0 {
                                bit ^= data[row * n + c];
                            }
                        }
                        word |= (bit as usize) << c;
                    }
                    words.insert(word);
                }
                let state =
                    CutState::css_state(BinaryMatrix::new(h, n, data, limits).unwrap(), limits);
                if words.len() != 1 << h {
                    assert!(matches!(state, Err(Error::DependentGenerators)));
                    continue;
                }
                let state = state.unwrap();
                let mut amplitudes = vec![0; 1usize << n];
                for word in words {
                    amplitudes[word] = 1;
                }
                verify_all_cuts(&state, &amplitudes);
            }
        }
    }
}
