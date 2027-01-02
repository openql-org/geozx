// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

use super::*;
use crate::{Cyclotomic8, Matrix};

fn scalar(n: i128) -> Result<Matrix> {
    Matrix::new(
        0,
        0,
        vec![Cyclotomic8::integer(n)],
        EvaluationLimits::default(),
    )
}
#[test]
fn semantic_result_classification_preserves_structural_errors() {
    assert_eq!(
        evaluation_relation(scalar(1), scalar(1)),
        Ok(SemanticRelation::Equal)
    );
    assert_eq!(
        evaluation_relation(scalar(1), scalar(2)),
        Ok(SemanticRelation::Different)
    );
    for error in [
        Error::UnsupportedPhase,
        Error::EvaluationLimit(None),
        Error::ArithmeticOverflow,
    ] {
        assert_eq!(
            evaluation_relation(Err(error.clone()), scalar(1)),
            Ok(SemanticRelation::Unknown(error.clone()))
        );
        assert_eq!(
            evaluation_relation(scalar(1), Err(error.clone())),
            Ok(SemanticRelation::Unknown(error))
        );
    }
    assert_eq!(
        evaluation_relation(Err(Error::InvalidBoundary), scalar(1)),
        Err(Error::InvalidBoundary)
    );
}

#[test]
fn an_unknown_operand_must_not_hide_a_structural_failure_in_the_other() {
    assert_eq!(
        evaluation_relation(Err(Error::UnsupportedPhase), Err(Error::InvalidBoundary)),
        Err(Error::InvalidBoundary)
    );
}

#[test]
fn two_unavailable_operands_remain_unknown() {
    assert_eq!(
        evaluation_relation(
            Err(Error::EvaluationLimit(None)),
            Err(Error::UnsupportedPhase)
        ),
        Ok(SemanticRelation::Unknown(Error::EvaluationLimit(None)))
    );
}
