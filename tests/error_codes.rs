// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
use geozx::Error;
#[test]
fn every_error_code_is_its_variant_name_without_payload() {
    use Error::*;
    for (error, expected) in [
        (ZeroDenominator, "ZeroDenominator"),
        (UnsupportedPhase, "UnsupportedPhase"),
        (EvaluationLimit, "EvaluationLimit"),
        (RankLimit, "RankLimit"),
        (StabilizerLimit, "StabilizerLimit"),
        (
            UnsupportedStabilizerOperation,
            "UnsupportedStabilizerOperation",
        ),
        (ImpossibleMeasurement, "ImpossibleMeasurement"),
        (InvalidStabilizerState, "InvalidStabilizerState"),
        (SpectrumLimit, "SpectrumLimit"),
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
        (GFlowLimit, "GFlowLimit"),
        (PauliFlowLimit, "PauliFlowLimit"),
        (InvalidPauliFlow, "InvalidPauliFlow"),
        (InvalidMeasurementLabels, "InvalidMeasurementLabels"),
        (InvalidGFlow, "InvalidGFlow"),
        (NoGFlow, "NoGFlow"),
        (NoPauliFlow, "NoPauliFlow"),
        (RoutingLimit, "RoutingLimit"),
        (NoRoute, "NoRoute"),
        (ProgramLimit, "ProgramLimit"),
        (InvalidProgram, "InvalidProgram"),
        (UnsupportedProgramOperation, "UnsupportedProgramOperation"),
        (InvalidPhaseGadget, "InvalidPhaseGadget"),
        (NumericalOverflow, "NumericalOverflow"),
        (NumericalPrecisionLoss, "NumericalPrecisionLoss"),
        (ConstructionLimit, "ConstructionLimit"),
        (QasmLimit, "QasmLimit"),
        (UnsupportedQasm, "UnsupportedQasm"),
        (QasmSyntax { offset: 17 }, "QasmSyntax"),
        (NotGraphLike, "NotGraphLike"),
        (GraphLikeLimit, "GraphLikeLimit"),
        (InvalidGraphRewrite, "InvalidGraphRewrite"),
        (ExtractionStalled, "ExtractionStalled"),
        (ExtractionLimit, "ExtractionLimit"),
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
        (TopologyLimit, "TopologyLimit"),
        (InterchangeLimit, "InterchangeLimit"),
        (InterchangeSyntax { offset: 3 }, "InterchangeSyntax"),
        (InvalidAnnealingSettings, "InvalidAnnealingSettings"),
        (InvalidTensorNetwork, "InvalidTensorNetwork"),
        (UnsupportedCoefficient, "UnsupportedCoefficient"),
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
