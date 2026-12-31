// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Exact graph phase-gadget fusion.
mod detect;
mod model;
mod transform;
pub use model::{GraphGadgetOptions, GraphGadgetReport, GraphGadgetStep};
pub use transform::fuse_phase_gadgets;
