// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Errors of the library.
use std::fmt;

pub type Result<T> = std::result::Result<T, Error>;

/// Input and finite-representation failures; never silently approximate. Later releases
/// can add variants, so a match needs a wildcard arm; `code` names every variant.
///
/// The variants for exceeded limits hold the name of the option or argument to raise, such as
/// `max_work`. None means that no option allows the size. `limit` returns this name.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// The denominator of a phase or an angle is zero.
    ZeroDenominator,
    /// Exact evaluation needs multiples of pi/4, or no solution was certified for an exchange of
    /// rotations.
    UnsupportedPhase,
    /// A limit for the size or the work of an evaluation is exceeded.
    EvaluationLimit(Option<&'static str>),
    /// A limit for the size or the work of a binary rank, or of a search for a rank
    /// decomposition, is exceeded.
    RankLimit(Option<&'static str>),
    /// A limit of a Clifford-state computation is exceeded.
    StabilizerLimit(Option<&'static str>),
    /// The operation is not Clifford.
    UnsupportedStabilizerOperation,
    /// The selected measurement outcome has probability zero.
    ImpossibleMeasurement,
    /// The rows of a stabilizer state are inconsistent.
    InvalidStabilizerState,
    /// A limit for the factors, the dimension, or the directions of a cut-rank functional is
    /// exceeded.
    SpectrumLimit(Option<&'static str>),
    /// An entry of a binary matrix is neither zero nor one.
    InvalidBinaryMatrix,
    /// An adjacency matrix is not that of a simple graph, or a diagram is not a supported pure
    /// state.
    InvalidGraphState,
    /// The generators of a CSS state are linearly dependent.
    DependentGenerators,
    /// A cut does not fit the factors or nodes, or its rank has no exact integer logarithm.
    InvalidCut,
    /// A functional has no direction or fewer than two samples.
    InvalidIntegrationSettings,
    /// Numbers of entries, axes, or wires do not agree.
    ShapeMismatch,
    /// Two diagrams have different dimensions, sites, or coordinates of a shared site.
    SpaceMismatch,
    /// Numbers of inputs or outputs do not fit a composition, a comparison, or an extraction.
    BoundaryTypeMismatch,
    /// A numerical tolerance is negative or not finite.
    InvalidTolerance,
    /// An exact value does not fit its finite representation.
    ArithmeticOverflow,
    /// A point, a direction, or a space has another dimension than the operation needs.
    DimensionMismatch { expected: usize, actual: usize },
    /// A coordinate is infinite or not a number.
    NonFiniteCoordinate,
    /// A distance, a cost, or a functional is outside the range of `f64`.
    GeometryOverflow,
    /// An embedding would reduce the dimension.
    InvalidEmbeddingDimension { source: usize, target: usize },
    /// The diagram has sites, transports, or Hadamard edges that the operation does not accept.
    ExpectedOrdinaryZx,
    /// A space of dimension zero has exactly one site.
    ZeroDimensionalSite,
    /// The space has no such site.
    UnknownSite,
    /// The diagram has no such node.
    UnknownNode,
    /// The diagram has no such edge.
    UnknownEdge,
    /// A spider has no phase, another node has one, or the operation needs a spider.
    InvalidPhase,
    /// A qubit does not exist, or occurs twice in one operation.
    InvalidQubit,
    /// A classical register is empty, or a classical register or bit does not exist.
    InvalidClassicalBit,
    /// A limit of a gflow search or check is exceeded.
    GFlowLimit(Option<&'static str>),
    /// A limit of a Pauli-flow or Pauli-web computation is exceeded.
    PauliFlowLimit(Option<&'static str>),
    /// A certificate is not a Pauli flow of the diagram.
    InvalidPauliFlow,
    /// The measurement labels do not fit the nodes that are measured.
    InvalidMeasurementLabels,
    /// A certificate is not a focused gflow of the diagram.
    InvalidGFlow,
    /// The diagram has no gflow.
    NoGFlow,
    /// The diagram has no Pauli flow for its labels.
    NoPauliFlow,
    /// A limit of a coupling graph or of routing is exceeded.
    RoutingLimit(Option<&'static str>),
    /// The coupling graph does not connect the qubits.
    NoRoute,
    /// A limit for qubits, gates, or their optimization is exceeded.
    ProgramLimit(Option<&'static str>),
    /// A gate does not fit the operation, or the parameters of a random program are invalid.
    InvalidProgram,
    /// The operation prepares or projects a qubit, which a gate program cannot express.
    UnsupportedProgramOperation,
    /// The qubits of a phase gadget are missing, repeated, or outside the program.
    InvalidPhaseGadget,
    /// A nonzero number is outside the range of `f64`.
    NumericalOverflow,
    /// Cancellation leaves too few digits of a number.
    NumericalPrecisionLoss,
    /// A limit for the size of a constructed diagram is exceeded.
    ConstructionLimit(Option<&'static str>),
    /// A limit for the bytes or tokens of OpenQASM, or for the bytes of the command line, is
    /// exceeded.
    QasmLimit(Option<&'static str>),
    /// OpenQASM is outside the supported subset, or a program cannot be written in it.
    UnsupportedQasm,
    /// The text is not OpenQASM 2.
    QasmSyntax { offset: usize },
    /// The diagram is not graph-like.
    NotGraphLike,
    /// A limit for the size or the work of a simplification is exceeded.
    GraphLikeLimit(Option<&'static str>),
    /// A rule does not apply to the selected nodes, or a lemma is not proved.
    InvalidGraphRewrite,
    /// No rule leads to a circuit. The diagram can still be unitary.
    ExtractionStalled,
    /// A limit of an extraction is exceeded.
    ExtractionLimit(Option<&'static str>),
    /// The diagram has changed since the match was found.
    StaleRewriteMatch,
    /// A rewrite would change the boundary, the space, or the cost in a forbidden way.
    RewriteInvariantViolation,
    /// A verification found that a result differs from its source.
    SemanticMismatch,
    /// Nodes or qubits at different sites are joined without a transport.
    NonLocalEdge,
    /// A generator of a braid is zero or needs more strands.
    InvalidBraid,
    /// The arcs do not form a planar link diagram, or the diagram is empty where a link is
    /// needed.
    InvalidLinkDiagram,
    /// The modulus of a field is not prime.
    InvalidModulus,
    /// A relator uses a generator that does not exist.
    InvalidPresentation,
    /// An element is not invertible, or not the needed root of unity.
    InvalidUnit,
    /// The maps are not inverse or do not satisfy the Yang-Baxter equation.
    InvalidYangBaxterOperator,
    /// A limit for a braid, a link, a group, or an invariant is exceeded.
    TopologyLimit(Option<&'static str>),
    /// A limit for the bytes or values of graph JSON is exceeded.
    InterchangeLimit(Option<&'static str>),
    /// The text is not version 1 of graph JSON.
    InterchangeSyntax { offset: usize },
    /// A temperature or the cooling factor is outside its range.
    InvalidAnnealingSettings,
    /// A tensor or an axis does not exist, or an axis is used twice or not at all.
    InvalidTensorNetwork,
    /// A coefficient is outside the domain of the operation.
    UnsupportedCoefficient,
    /// A modulus is zero, or an automorphism of a cyclotomic field is not a unit modulo it.
    InvalidNumberField,
    /// Maps of a local system are not inverse, or its orbits or ranks do not fit together.
    InvalidLocalSystem,
    /// A multiplication table is not that of a group, an action violates its laws, or an
    /// element or a point does not exist.
    InvalidGroupAction,
    /// A matrix is not symmetric and positive semidefinite, or a metric has a null space.
    InvalidMetric,
    /// Differentials do not fit together, or two in succession do not give zero.
    InvalidCochainComplex,
    /// A distance or a time is negative, a scale is not positive, one of them is not
    /// finite, or a number of copies or digits is zero.
    InvalidScale,
    /// The ordered inputs and outputs are not exactly the boundary nodes.
    InvalidBoundary,
    /// A node has the wrong number of edges, or an axiom has no connecting wire.
    InvalidArity { expected: usize, actual: usize },
}
impl Error {
    /// Stable machine-readable identifier, equal to the variant name.
    pub fn code(&self) -> &'static str {
        match self {
            Self::ZeroDenominator => "ZeroDenominator",
            Self::UnsupportedPhase => "UnsupportedPhase",
            Self::EvaluationLimit(_) => "EvaluationLimit",
            Self::RankLimit(_) => "RankLimit",
            Self::StabilizerLimit(_) => "StabilizerLimit",
            Self::UnsupportedStabilizerOperation => "UnsupportedStabilizerOperation",
            Self::ImpossibleMeasurement => "ImpossibleMeasurement",
            Self::InvalidStabilizerState => "InvalidStabilizerState",
            Self::SpectrumLimit(_) => "SpectrumLimit",
            Self::InvalidBinaryMatrix => "InvalidBinaryMatrix",
            Self::InvalidGraphState => "InvalidGraphState",
            Self::DependentGenerators => "DependentGenerators",
            Self::InvalidCut => "InvalidCut",
            Self::InvalidIntegrationSettings => "InvalidIntegrationSettings",
            Self::ShapeMismatch => "ShapeMismatch",
            Self::SpaceMismatch => "SpaceMismatch",
            Self::BoundaryTypeMismatch => "BoundaryTypeMismatch",
            Self::InvalidTolerance => "InvalidTolerance",
            Self::ArithmeticOverflow => "ArithmeticOverflow",
            Self::DimensionMismatch { .. } => "DimensionMismatch",
            Self::NonFiniteCoordinate => "NonFiniteCoordinate",
            Self::GeometryOverflow => "GeometryOverflow",
            Self::InvalidEmbeddingDimension { .. } => "InvalidEmbeddingDimension",
            Self::ExpectedOrdinaryZx => "ExpectedOrdinaryZx",
            Self::ZeroDimensionalSite => "ZeroDimensionalSite",
            Self::UnknownSite => "UnknownSite",
            Self::UnknownNode => "UnknownNode",
            Self::UnknownEdge => "UnknownEdge",
            Self::InvalidPhase => "InvalidPhase",
            Self::InvalidQubit => "InvalidQubit",
            Self::InvalidClassicalBit => "InvalidClassicalBit",
            Self::GFlowLimit(_) => "GFlowLimit",
            Self::PauliFlowLimit(_) => "PauliFlowLimit",
            Self::InvalidPauliFlow => "InvalidPauliFlow",
            Self::InvalidMeasurementLabels => "InvalidMeasurementLabels",
            Self::InvalidGFlow => "InvalidGFlow",
            Self::NoGFlow => "NoGFlow",
            Self::NoPauliFlow => "NoPauliFlow",
            Self::RoutingLimit(_) => "RoutingLimit",
            Self::NoRoute => "NoRoute",
            Self::ProgramLimit(_) => "ProgramLimit",
            Self::InvalidProgram => "InvalidProgram",
            Self::UnsupportedProgramOperation => "UnsupportedProgramOperation",
            Self::InvalidPhaseGadget => "InvalidPhaseGadget",
            Self::NumericalOverflow => "NumericalOverflow",
            Self::NumericalPrecisionLoss => "NumericalPrecisionLoss",
            Self::ConstructionLimit(_) => "ConstructionLimit",
            Self::QasmLimit(_) => "QasmLimit",
            Self::UnsupportedQasm => "UnsupportedQasm",
            Self::QasmSyntax { .. } => "QasmSyntax",
            Self::NotGraphLike => "NotGraphLike",
            Self::GraphLikeLimit(_) => "GraphLikeLimit",
            Self::InvalidGraphRewrite => "InvalidGraphRewrite",
            Self::ExtractionStalled => "ExtractionStalled",
            Self::ExtractionLimit(_) => "ExtractionLimit",
            Self::StaleRewriteMatch => "StaleRewriteMatch",
            Self::RewriteInvariantViolation => "RewriteInvariantViolation",
            Self::SemanticMismatch => "SemanticMismatch",
            Self::NonLocalEdge => "NonLocalEdge",
            Self::InvalidBraid => "InvalidBraid",
            Self::InvalidLinkDiagram => "InvalidLinkDiagram",
            Self::InvalidModulus => "InvalidModulus",
            Self::InvalidPresentation => "InvalidPresentation",
            Self::InvalidUnit => "InvalidUnit",
            Self::InvalidYangBaxterOperator => "InvalidYangBaxterOperator",
            Self::TopologyLimit(_) => "TopologyLimit",
            Self::InterchangeLimit(_) => "InterchangeLimit",
            Self::InterchangeSyntax { .. } => "InterchangeSyntax",
            Self::InvalidAnnealingSettings => "InvalidAnnealingSettings",
            Self::InvalidTensorNetwork => "InvalidTensorNetwork",
            Self::UnsupportedCoefficient => "UnsupportedCoefficient",
            Self::InvalidNumberField => "InvalidNumberField",
            Self::InvalidLocalSystem => "InvalidLocalSystem",
            Self::InvalidGroupAction => "InvalidGroupAction",
            Self::InvalidMetric => "InvalidMetric",
            Self::InvalidCochainComplex => "InvalidCochainComplex",
            Self::InvalidScale => "InvalidScale",
            Self::InvalidBoundary => "InvalidBoundary",
            Self::InvalidArity { .. } => "InvalidArity",
        }
    }
}
impl Error {
    /// The name of the option or argument whose limit is exceeded. None for other errors, and
    /// for a size that no option allows, because it does not fit its integer type or is above a
    /// fixed bound.
    pub fn limit(&self) -> Option<&'static str> {
        match self {
            Self::EvaluationLimit(limit)
            | Self::RankLimit(limit)
            | Self::StabilizerLimit(limit)
            | Self::SpectrumLimit(limit)
            | Self::GFlowLimit(limit)
            | Self::PauliFlowLimit(limit)
            | Self::RoutingLimit(limit)
            | Self::ProgramLimit(limit)
            | Self::ConstructionLimit(limit)
            | Self::QasmLimit(limit)
            | Self::GraphLikeLimit(limit)
            | Self::ExtractionLimit(limit)
            | Self::TopologyLimit(limit)
            | Self::InterchangeLimit(limit) => *limit,
            _ => None,
        }
    }
    /// Line and column, both from one, of a syntax error in the text that was read. Columns
    /// count characters. None for errors without a position.
    pub fn position(&self, source: &str) -> Option<(usize, usize)> {
        let (Self::QasmSyntax { offset } | Self::InterchangeSyntax { offset }) = self else {
            return None;
        };
        let before = &source.as_bytes()[..source.len().min(*offset)];
        let start = before
            .iter()
            .rposition(|&b| b == b'\n')
            .map_or(0, |k| k + 1);
        let line = before.iter().filter(|&&b| b == b'\n').count() + 1;
        let column = String::from_utf8_lossy(&before[start..]).chars().count() + 1;
        Some((line, column))
    }
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.limit() {
            Some(limit) => write!(f, "{} ({limit})", self.code()),
            // The code alone stands for a size that no option allows.
            None => f.write_str(format!("{self:?}").trim_end_matches("(None)")),
        }
    }
}
impl std::error::Error for Error {}
/// The amount if it is at most `limit`, which is the value of the option `name`. An amount that
/// overflows its type is None, and no option allows it.
pub(crate) fn within(
    amount: Option<usize>,
    limit: usize,
    name: &'static str,
    error: fn(Option<&'static str>) -> Error,
) -> Result<usize> {
    let amount = amount.ok_or(error(None))?;
    if amount > limit {
        return Err(error(Some(name)));
    }
    Ok(amount)
}
