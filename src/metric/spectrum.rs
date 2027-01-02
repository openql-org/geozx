// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Geometric cut-rank evaluation for explicit nonzero graph and CSS support states.
use crate::binary::{BinaryMatrix, RankLimits};
use crate::error::within;
use crate::{Error, EuclideanSpace, Result, SiteId, random::Random};
use std::f64::consts::{PI, TAU};

#[derive(Debug, Clone)]
enum StateKind {
    Graph(BinaryMatrix),
    Css(BinaryMatrix),
    CopiedGraph {
        adjacency: BinaryMatrix,
        groups: Vec<usize>,
    },
    /// Flattening ranks of cuts keeping factor zero on the false side; bit j is the
    /// side of factor j + 1.
    Tabulated {
        factors: usize,
        ranks: Vec<usize>,
    },
}
/// Validated nonzero state family; this type cannot silently reinterpret a general ZX graph.
#[derive(Debug, Clone)]
pub struct CutState {
    kind: StateKind,
}
#[path = "state_import.rs"]
mod state_import;
impl CutState {
    /// Classify a pure graph/copied-graph tensor, retaining output factor order.
    pub fn from_graph(graph: &crate::Graph, limits: RankLimits) -> Result<Self> {
        state_import::from_graph(graph, limits)
    }

    pub fn graph_state(adjacency: BinaryMatrix, limits: RankLimits) -> Result<Self> {
        if adjacency.rows() != adjacency.columns() {
            return Err(Error::InvalidGraphState);
        }
        // Enforce a work budget before scanning the adjacency table.
        adjacency.rank(limits)?;
        let n = adjacency.rows();
        for row in 0..n {
            if adjacency.get(row, row) != Some(0) {
                return Err(Error::InvalidGraphState);
            }
            for column in 0..row {
                if adjacency.get(row, column) != adjacency.get(column, row) {
                    return Err(Error::InvalidGraphState);
                }
            }
        }
        Ok(Self {
            kind: StateKind::Graph(adjacency),
        })
    }
    /// The support state sum_x |x G>, requiring a full-row-rank binary generator G.
    pub fn css_state(generator: BinaryMatrix, limits: RankLimits) -> Result<Self> {
        if generator.rank(limits)? != generator.rows() {
            return Err(Error::DependentGenerators);
        }
        Ok(Self {
            kind: StateKind::Css(generator),
        })
    }
    pub(crate) fn tabulated(factors: usize, ranks: Vec<usize>) -> Self {
        Self {
            kind: StateKind::Tabulated { factors, ranks },
        }
    }
    pub fn factors(&self) -> usize {
        match &self.kind {
            StateKind::Tabulated { factors, .. } => *factors,
            StateKind::Graph(a) | StateKind::Css(a) => a.columns(),
            StateKind::CopiedGraph { groups, .. } => groups.len(),
        }
    }
    /// Exact flattening rank of a state built from a dense tensor.
    fn tabulated_rank(&self, side: &[bool]) -> Option<usize> {
        let StateKind::Tabulated { ranks, .. } = &self.kind else {
            return None;
        };
        let flip = side.first().copied().unwrap_or(false);
        let rest = side.iter().skip(1).enumerate();
        let index = rest.fold(0, |k, (j, &bit)| k | usize::from(bit != flip) << j);
        ranks.get(index).copied()
    }
    /// Base-two logarithm of the exact cut rank, rounded to f64 if it is irrational.
    pub fn log2_cut_rank_estimate(&self, side: &[bool], limits: RankLimits) -> Result<f64> {
        if side.len() != self.factors() {
            return Err(Error::InvalidCut);
        }
        match self.tabulated_rank(side) {
            Some(rank) => Ok((rank as f64).log2()),
            None => Ok(self.log2_cut_rank(side, limits)? as f64),
        }
    }
    /// Exact base-two logarithm of the flattening rank. For a dense tensor whose rank is
    /// not a power of two, no integer is exact and the result is InvalidCut.
    pub fn log2_cut_rank(&self, side: &[bool], limits: RankLimits) -> Result<usize> {
        if side.len() != self.factors() {
            return Err(Error::InvalidCut);
        }
        let a: Vec<_> = side
            .iter()
            .enumerate()
            .filter_map(|(j, &bit)| bit.then_some(j))
            .collect();
        let b: Vec<_> = side
            .iter()
            .enumerate()
            .filter_map(|(j, &bit)| (!bit).then_some(j))
            .collect();
        match &self.kind {
            StateKind::Tabulated { .. } => {
                let rank = self.tabulated_rank(side).filter(|r| r.is_power_of_two());
                rank.map(|r| r.ilog2() as usize).ok_or(Error::InvalidCut)
            }
            StateKind::Graph(matrix) => matrix.submatrix(&a, &b, limits)?.rank(limits),
            StateKind::CopiedGraph { adjacency, groups } => {
                let mut status = vec![0u8; adjacency.rows()];
                for (i, &g) in groups.iter().enumerate() {
                    status[g] |= if side[i] { 1 } else { 2 };
                }
                let a: Vec<_> = status
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &s)| (s == 1).then_some(i))
                    .collect();
                let b: Vec<_> = status
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &s)| (s == 2).then_some(i))
                    .collect();
                let shared = status.iter().filter(|&&s| s == 3).count();
                Ok(shared + adjacency.submatrix(&a, &b, limits)?.rank(limits)?)
            }
            StateKind::Css(matrix) => {
                let rows: Vec<_> = (0..matrix.rows()).collect();
                let ra = matrix.submatrix(&rows, &a, limits)?.rank(limits)?;
                let rb = matrix.submatrix(&rows, &b, limits)?.rank(limits)?;
                ra.checked_add(rb)
                    .and_then(|r| r.checked_sub(matrix.rows()))
                    .ok_or(Error::ArithmeticOverflow)
            }
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct SpectrumLimits {
    pub rank: RankLimits,
    pub max_factors: usize,
    pub max_dimension: usize,
    pub max_directions: usize,
    pub max_cut_evaluations: usize,
}
impl Default for SpectrumLimits {
    fn default() -> Self {
        Self {
            rank: RankLimits::default(),
            max_factors: 64,
            max_dimension: 64,
            max_directions: 65_536,
            max_cut_evaluations: 262_144,
        }
    }
}
#[derive(Debug, Clone, Copy)]
pub struct SpectrumOptions {
    /// Coarse planar midpoint count; a second grid has twice this count.
    pub planar_directions: usize,
    pub gaussian_samples: usize,
    pub seed: u64,
    pub limits: SpectrumLimits,
}
impl Default for SpectrumOptions {
    fn default() -> Self {
        Self {
            planar_directions: 256,
            gaussian_samples: 4096,
            seed: 0,
            limits: SpectrumLimits::default(),
        }
    }
}
#[derive(Debug, Clone, PartialEq)]
pub enum IntegrationMethod {
    ZeroDimensional,
    Line,
    /// Grid difference is a diagnostic, not a rigorous error bound.
    PlanarMidpoint {
        directions: usize,
        refinement_difference: f64,
    },
    /// Variance is for the scaled Gaussian projection samples; no deterministic bound.
    GaussianMonteCarlo {
        seed: u64,
        samples: usize,
        sample_variance: f64,
        standard_error: f64,
    },
}
/// Geometric cut-rank functional estimate, not a certified numerical lower bound or minimum.
#[derive(Debug, Clone, PartialEq)]
pub struct SpectrumEstimate {
    pub value: f64,
    pub method: IntegrationMethod,
}
#[derive(Debug, Clone)]
pub struct PlacedState {
    state: CutState,
    space: EuclideanSpace,
    sites: Vec<SiteId>,
}
impl PlacedState {
    /// Import supported tensor semantics and place each factor at its output boundary.
    pub fn from_graph(graph: &crate::Graph, limits: RankLimits) -> Result<Self> {
        let state = CutState::from_graph(graph, limits)?;
        let mut sites = vec![];
        for &id in graph.outputs() {
            sites.push(graph.node(id)?.site);
        }
        Self::new(state, graph.space().clone(), sites)
    }

    pub fn new(state: CutState, space: EuclideanSpace, sites: Vec<SiteId>) -> Result<Self> {
        space.validate()?;
        if sites.len() != state.factors() {
            return Err(Error::ShapeMismatch);
        }
        for &site in &sites {
            space.site(site)?;
        }
        Ok(Self {
            state,
            space,
            sites,
        })
    }
    pub fn state(&self) -> &CutState {
        &self.state
    }
    pub fn space(&self) -> &EuclideanSpace {
        &self.space
    }
    pub fn sites(&self) -> &[SiteId] {
        &self.sites
    }
    fn check_budget(&self, directions: usize, limits: SpectrumLimits) -> Result<()> {
        let cuts = directions.checked_mul(self.sites.len().saturating_sub(1));
        for (amount, limit, name) in [
            (Some(self.sites.len()), limits.max_factors, "max_factors"),
            (
                Some(self.space.dimension()),
                limits.max_dimension,
                "max_dimension",
            ),
            (Some(directions), limits.max_directions, "max_directions"),
            (cuts, limits.max_cut_evaluations, "max_cut_evaluations"),
        ] {
            within(amount, limit, name, Error::SpectrumLimit)?;
        }
        Ok(())
    }
    /// Integral over thresholds for one direction. Exact ranks, f64 projections/lengths.
    /// All factors at an equal projection move across the cut together.
    pub fn projection_integral(&self, direction: &[f64], limits: SpectrumLimits) -> Result<f64> {
        self.check_budget(1, limits)?;
        if direction.len() != self.space.dimension() {
            return Err(Error::DimensionMismatch {
                expected: self.space.dimension(),
                actual: direction.len(),
            });
        }
        if direction.iter().any(|v| !v.is_finite()) {
            return Err(Error::NonFiniteCoordinate);
        }
        // Project relative coordinates so a common large translation cannot
        // destroy small geometric gaps through cancellation after projection.
        let origin = match self.sites.first() {
            Some(&site) => self.space.site(site)?.coordinates(),
            None => &[],
        };
        let mut projections = Vec::with_capacity(self.sites.len());
        for (index, &site) in self.sites.iter().enumerate() {
            let mut dot = 0.;
            for ((&x, &reference), &d) in self
                .space
                .site(site)?
                .coordinates()
                .iter()
                .zip(origin)
                .zip(direction)
            {
                dot += (x - reference) * d;
            }
            if !dot.is_finite() {
                return Err(Error::GeometryOverflow);
            }
            projections.push((dot, index));
        }
        projections.sort_by(|a, b| a.0.total_cmp(&b.0).then(a.1.cmp(&b.1)));
        let mut side = vec![true; self.sites.len()];
        let mut index = 0;
        let mut sum = 0.;
        while index < projections.len() {
            let value = projections[index].0;
            while index < projections.len() && projections[index].0 == value {
                side[projections[index].1] = false;
                index += 1;
            }
            if index < projections.len() {
                let gap = projections[index].0 - value;
                let rank = self.state.log2_cut_rank_estimate(&side, limits.rank)?;
                sum += gap * rank;
                if !gap.is_finite() || !sum.is_finite() {
                    return Err(Error::GeometryOverflow);
                }
            }
        }
        Ok(sum)
    }
    pub fn estimate(&self, options: SpectrumOptions) -> Result<SpectrumEstimate> {
        match self.space.dimension() {
            0 => {
                self.check_budget(0, options.limits)?;
                Ok(SpectrumEstimate {
                    value: 0.,
                    method: IntegrationMethod::ZeroDimensional,
                })
            }
            1 => Ok(SpectrumEstimate {
                value: self.projection_integral(&[1.], options.limits)?,
                method: IntegrationMethod::Line,
            }),
            2 => self.planar(options),
            _ => self.gaussian(options),
        }
    }
    fn planar(&self, options: SpectrumOptions) -> Result<SpectrumEstimate> {
        let coarse = options.planar_directions;
        if coarse == 0 {
            return Err(Error::InvalidIntegrationSettings);
        }
        let fine = coarse.checked_mul(2).ok_or(Error::SpectrumLimit(None))?;
        self.check_budget(
            coarse.checked_add(fine).ok_or(Error::SpectrumLimit(None))?,
            options.limits,
        )?;
        let grid = |count: usize| -> Result<f64> {
            let mut sum = 0.;
            for j in 0..count {
                let theta = (j as f64 + 0.5) * PI / count as f64;
                sum += self.projection_integral(&[theta.cos(), theta.sin()], options.limits)?;
                if !sum.is_finite() {
                    return Err(Error::GeometryOverflow);
                }
            }
            let value = (sum / count as f64) * (PI / 2.);
            if !value.is_finite() {
                return Err(Error::GeometryOverflow);
            }
            Ok(value)
        };
        let a = grid(coarse)?;
        let b = grid(fine)?;
        Ok(SpectrumEstimate {
            value: b,
            method: IntegrationMethod::PlanarMidpoint {
                directions: fine,
                refinement_difference: (b - a).abs(),
            },
        })
    }
    fn gaussian(&self, options: SpectrumOptions) -> Result<SpectrumEstimate> {
        if options.gaussian_samples < 2 {
            return Err(Error::InvalidIntegrationSettings);
        }
        self.check_budget(options.gaussian_samples, options.limits)?;
        let mut random = Gaussian::new(options.seed);
        let mut mean = 0.;
        let mut m2 = 0.;
        let mut direction = vec![0.; self.space.dimension()];
        for sample in 0..options.gaussian_samples {
            for x in &mut direction {
                *x = random.next();
            }
            let value = (PI / 2.).sqrt() * self.projection_integral(&direction, options.limits)?;
            let delta = value - mean;
            mean += delta / (sample + 1) as f64;
            m2 += delta * (value - mean);
            if !mean.is_finite() || !m2.is_finite() {
                return Err(Error::GeometryOverflow);
            }
        }
        let variance = (m2 / (options.gaussian_samples - 1) as f64).max(0.);
        let standard_error = (variance / options.gaussian_samples as f64).sqrt();
        Ok(SpectrumEstimate {
            value: mean,
            method: IntegrationMethod::GaussianMonteCarlo {
                seed: options.seed,
                samples: options.gaussian_samples,
                sample_variance: variance,
                standard_error,
            },
        })
    }
}

struct Gaussian {
    random: Random,
    spare: Option<f64>,
}
impl Gaussian {
    fn new(seed: u64) -> Self {
        Self {
            random: Random(seed),
            spare: None,
        }
    }
    /// A midpoint of 2^52 equal parts of (0, 1), never zero, so that its logarithm is finite.
    fn uniform(&mut self) -> f64 {
        ((self.random.next() >> 12) as f64 + 0.5) / (1u64 << 52) as f64
    }
    fn next(&mut self) -> f64 {
        if let Some(value) = self.spare.take() {
            return value;
        }
        let radius = (-2. * self.uniform().ln()).sqrt();
        let theta = TAU * self.uniform();
        self.spare = Some(radius * theta.sin());
        radius * theta.cos()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/spectrum.rs"]
mod tests;
