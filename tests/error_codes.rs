// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::Error;
#[test]
fn every_error_code_is_its_variant_name_without_payload() {
    use Error::*;
    for (error, expected) in [
        (ZeroDenominator, "ZeroDenominator"),
        (UnsupportedPhase, "UnsupportedPhase"),
        (EvaluationLimit(Some("max_work")), "EvaluationLimit"),
        (RankLimit(Some("max_work")), "RankLimit"),
        (StabilizerLimit(Some("max_work")), "StabilizerLimit"),
        (
            UnsupportedStabilizerOperation,
            "UnsupportedStabilizerOperation",
        ),
        (ImpossibleMeasurement, "ImpossibleMeasurement"),
        (InvalidStabilizerState, "InvalidStabilizerState"),
        (SpectrumLimit(Some("max_work")), "SpectrumLimit"),
        (InvalidBinaryMatrix, "InvalidBinaryMatrix"),
        (InvalidGraphState, "InvalidGraphState"),
        (DependentGenerators, "DependentGenerators"),
        (InvalidCut, "InvalidCut"),
        (InvalidIntegrationSettings, "InvalidIntegrationSettings"),
        (ShapeMismatch, "ShapeMismatch"),
        (SpaceMismatch, "SpaceMismatch"),
        (BoundaryTypeMismatch, "BoundaryTypeMismatch"),
        (InvalidTolerance, "InvalidTolerance"),
        (ArithmeticOverflow, "ArithmeticOverflow"),
        (
            DimensionMismatch {
                expected: 2,
                actual: 3,
            },
            "DimensionMismatch",
        ),
        (NonFiniteCoordinate, "NonFiniteCoordinate"),
        (GeometryOverflow, "GeometryOverflow"),
        (
            InvalidEmbeddingDimension {
                source: 3,
                target: 2,
            },
            "InvalidEmbeddingDimension",
        ),
        (ExpectedOrdinaryZx, "ExpectedOrdinaryZx"),
        (ZeroDimensionalSite, "ZeroDimensionalSite"),
        (UnknownSite, "UnknownSite"),
        (UnknownNode, "UnknownNode"),
        (UnknownEdge, "UnknownEdge"),
        (InvalidPhase, "InvalidPhase"),
        (InvalidQubit, "InvalidQubit"),
        (InvalidClassicalBit, "InvalidClassicalBit"),
        (GFlowLimit(Some("max_work")), "GFlowLimit"),
        (PauliFlowLimit(Some("max_work")), "PauliFlowLimit"),
        (InvalidPauliFlow, "InvalidPauliFlow"),
        (InvalidMeasurementLabels, "InvalidMeasurementLabels"),
        (InvalidGFlow, "InvalidGFlow"),
        (NoGFlow, "NoGFlow"),
        (NoPauliFlow, "NoPauliFlow"),
        (RoutingLimit(Some("max_work")), "RoutingLimit"),
        (NoRoute, "NoRoute"),
        (ProgramLimit(Some("max_work")), "ProgramLimit"),
        (InvalidProgram, "InvalidProgram"),
        (UnsupportedProgramOperation, "UnsupportedProgramOperation"),
        (InvalidPhaseGadget, "InvalidPhaseGadget"),
        (NumericalOverflow, "NumericalOverflow"),
        (NumericalPrecisionLoss, "NumericalPrecisionLoss"),
        (ConstructionLimit(Some("max_work")), "ConstructionLimit"),
        (QasmLimit(Some("max_work")), "QasmLimit"),
        (UnsupportedQasm, "UnsupportedQasm"),
        (QasmSyntax { offset: 17 }, "QasmSyntax"),
        (NotGraphLike, "NotGraphLike"),
        (GraphLikeLimit(Some("max_work")), "GraphLikeLimit"),
        (InvalidGraphRewrite, "InvalidGraphRewrite"),
        (ExtractionStalled, "ExtractionStalled"),
        (ExtractionLimit(Some("max_work")), "ExtractionLimit"),
        (StaleRewriteMatch, "StaleRewriteMatch"),
        (RewriteInvariantViolation, "RewriteInvariantViolation"),
        (SemanticMismatch, "SemanticMismatch"),
        (NonLocalEdge, "NonLocalEdge"),
        (InvalidBraid, "InvalidBraid"),
        (InvalidLinkDiagram, "InvalidLinkDiagram"),
        (InvalidModulus, "InvalidModulus"),
        (InvalidPresentation, "InvalidPresentation"),
        (InvalidUnit, "InvalidUnit"),
        (InvalidYangBaxterOperator, "InvalidYangBaxterOperator"),
        (TopologyLimit(Some("max_work")), "TopologyLimit"),
        (InterchangeLimit(Some("max_work")), "InterchangeLimit"),
        (InterchangeSyntax { offset: 3 }, "InterchangeSyntax"),
        (InvalidAnnealingSettings, "InvalidAnnealingSettings"),
        (InvalidTensorNetwork, "InvalidTensorNetwork"),
        (UnsupportedCoefficient, "UnsupportedCoefficient"),
        (InvalidNumberField, "InvalidNumberField"),
        (InvalidLocalSystem, "InvalidLocalSystem"),
        (InvalidGroupAction, "InvalidGroupAction"),
        (InvalidMetric, "InvalidMetric"),
        (InvalidCochainComplex, "InvalidCochainComplex"),
        (InvalidScale, "InvalidScale"),
        (InvalidBoundary, "InvalidBoundary"),
        (
            InvalidArity {
                expected: 2,
                actual: 1,
            },
            "InvalidArity",
        ),
    ] {
        assert_eq!(error.code(), expected);
    }
    for offset in [0, usize::MAX] {
        assert_eq!(QasmSyntax { offset }.code(), "QasmSyntax");
    }
}
#[test]
fn errors_name_the_limit_to_raise() {
    let work = Error::EvaluationLimit(Some("max_work"));
    assert_eq!(work.limit(), Some("max_work"));
    assert_eq!(work.to_string(), "EvaluationLimit (max_work)");
    let size = Error::EvaluationLimit(None);
    assert_eq!((size.limit(), size.code()), (None, "EvaluationLimit"));
    assert_eq!(size.to_string(), "EvaluationLimit");
    assert_eq!(Error::InvalidQubit.limit(), None);
    assert_eq!(Error::InvalidQubit.to_string(), "InvalidQubit");
}
