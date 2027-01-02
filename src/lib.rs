// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

#![doc = include_str!("../README.md")]
pub mod algebra;
pub mod arithmetic_curve;
pub mod arithmetic_tensor;
pub mod category;
pub mod cli;
pub mod error;
pub mod representation;
pub mod tensor_network;
pub mod topology;
pub mod zh;

// Private layers; every module below keeps one public path at the crate root.
mod circuits;
mod metric;
mod semantics;
mod zx;

pub(crate) use algebra::random;
pub use algebra::{angle, binary, global_factor, pauli, phase, scalar};
pub use circuits::{
    circuit, diagram, dynamic_program, generate, optimization, pauli_synthesis, phase_gadget,
    phase_teleportation, program, qasm, routing, stabilizer, t_reduction,
};
pub(crate) use circuits::{construction, lowering, phase_polynomial};
pub use metric::{geometric, geometry, quantitative, space, spectrum};
pub(crate) use semantics::disjoint_set;
pub use semantics::{contraction, numeric, tensor};
pub use zx::{
    boolean_diagram, extraction, gflow, graph, graph_gadget, graphlike, interchange,
    measurement_pattern, pauli_flow, pauli_web, rank_width, rewrite, simplify,
};
pub(crate) use zx::{net, open_graph};

pub use angle::RationalAngle;
pub use binary::{BinaryMatrix, RankLimits};
pub use error::{Error, Result};
pub use geometry::{WireCost, wire_cost};
pub use global_factor::GlobalFactor;
pub use graph::{EdgeId, EdgeKind, Graph, LayoutPoint, NodeId, NodeKind, Port};
pub use phase::RationalPhase;
pub use scalar::Cyclotomic8;
pub use space::{EuclideanSpace, Point, SiteId};
pub use tensor::{EvaluationLimits, Matrix, evaluate, evaluate_reference};
