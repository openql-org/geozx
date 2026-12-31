// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use super::*;
#[test]
fn independent_semantic_commit_gate_rejects_a_wrong_scalar() {
    let before = Graph::default();
    let mut after = before.clone();
    after.multiply_scalar(C::integer(2)).unwrap();
    assert_eq!(
        verify(&before, &after, Verification::default()),
        Err(Error::SemanticMismatch)
    );
}

#[test]
fn semantic_commit_gate_accepts_identity_and_records_skipped_comparison() {
    let graph = Graph::default();
    assert_eq!(
        verify(&graph, &graph, Verification::default()),
        Ok(SemanticVerification::Exact)
    );
    assert_eq!(
        verify(&graph, &graph, Verification::NotRequested),
        Ok(SemanticVerification::NotRequested)
    );
}
