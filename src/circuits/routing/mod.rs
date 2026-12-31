// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Connectivity-constrained routing of unplaced programs, preserving wire order.
mod blocks;
mod model;
mod route;
mod topology;
pub use blocks::{BlockRoutingReport, route_blocks};
pub use model::{RoutingOptions, RoutingReport, RoutingVerificationBasis};
pub use route::route;
pub use topology::{CouplingLimits, CouplingMap};

mod weighted;
mod weighted_topology;
pub use weighted::{
    PlacementPolicy, WeightedRoutingOptions, WeightedRoutingReport, route_weighted,
};
pub use weighted_topology::WeightedCouplingMap;
