// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Geometric realization cost, independent of algebraic tensor semantics.
use crate::{Error, Graph, Result};

/// f64 approximation of a diagram's realization cost, not a minimum or lower bound.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct WireCost {
    pub value: f64,
    pub transport_count: usize,
}

/// Sum of Euclidean transport lengths for qubit edges (log2(2)=1).
/// Each parallel edge is counted independently. Local operations cost zero.
pub fn wire_cost(graph: &Graph) -> Result<WireCost> {
    wire_cost_with(graph, &EuclideanMetric)
}

/// User-defined transport distances over the graph's site registry.
pub trait TransportMetric {
    fn distance(
        &self,
        space: &crate::EuclideanSpace,
        a: crate::SiteId,
        b: crate::SiteId,
    ) -> Result<f64>;
}
pub struct EuclideanMetric;
impl TransportMetric for EuclideanMetric {
    fn distance(
        &self,
        space: &crate::EuclideanSpace,
        a: crate::SiteId,
        b: crate::SiteId,
    ) -> Result<f64> {
        space.distance(a, b)
    }
}
pub fn wire_cost_with(graph: &Graph, metric: &dyn TransportMetric) -> Result<WireCost> {
    graph.validate()?;
    let mut value = 0.0;
    let mut compensation = 0.0;
    let mut transport_count = 0;
    for (_, edge) in graph.edges() {
        if edge.kind != crate::EdgeKind::Transport {
            continue;
        }
        let a = graph.node(edge.endpoints[0])?.site;
        let b = graph.node(edge.endpoints[1])?.site;
        let length = metric.distance(graph.space(), a, b)?;
        if !length.is_finite() || length < 0. {
            return Err(Error::GeometryOverflow);
        }
        // Deterministic compensated sum in edge-ID order; still a numerical estimate.
        let adjusted = length - compensation;
        let next = value + adjusted;
        if !next.is_finite() {
            return Err(Error::GeometryOverflow);
        }
        compensation = (next - value) - adjusted;
        value = next;
        transport_count += 1;
    }
    Ok(WireCost {
        value,
        transport_count,
    })
}

/// Outward bounds on the Euclidean cost of the exact stored binary64 coordinates.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CostInterval {
    pub lower: f64,
    pub upper: f64,
}
impl CostInterval {
    pub fn checked_add(self, other: Self) -> Result<Self> {
        for value in [self, other] {
            if !value.lower.is_finite()
                || !value.upper.is_finite()
                || value.lower < 0.
                || value.upper < value.lower
            {
                return Err(Error::GeometryOverflow);
            }
        }
        let lower = (self.lower + other.lower).next_down().max(0.);
        let upper = (self.upper + other.upper).next_up();
        if !upper.is_finite() {
            return Err(Error::GeometryOverflow);
        }
        Ok(Self { lower, upper })
    }
}
pub fn distance_bounds(
    space: &crate::EuclideanSpace,
    a: crate::SiteId,
    b: crate::SiteId,
) -> Result<CostInterval> {
    let (a, b) = (space.site(a)?.coordinates(), space.site(b)?.coordinates());
    if a == b {
        return Ok(CostInterval {
            lower: 0.,
            upper: 0.,
        });
    }
    let (mut lower, mut upper) = (0f64, 0f64);
    for (&x, &y) in a.iter().zip(b) {
        let difference = x - y;
        let (lo, hi) = (difference.next_down(), difference.next_up());
        let min = if lo <= 0. && hi >= 0. {
            0.
        } else {
            lo.abs().min(hi.abs())
        };
        let max = lo.abs().max(hi.abs());
        lower = (lower + (min * min).next_down().max(0.))
            .next_down()
            .max(0.);
        upper = (upper + (max * max).next_up()).next_up();
    }
    let result = CostInterval {
        lower: lower.sqrt().next_down().max(0.),
        upper: upper.sqrt().next_up(),
    };
    if !result.lower.is_finite() || !result.upper.is_finite() {
        return Err(Error::GeometryOverflow);
    }
    Ok(result)
}
pub(crate) fn bounds_for_sites(
    space: &crate::EuclideanSpace,
    sites: impl IntoIterator<Item = (crate::SiteId, crate::SiteId)>,
) -> Result<CostInterval> {
    let mut result = CostInterval {
        lower: 0.,
        upper: 0.,
    };
    for (a, b) in sites {
        let next = distance_bounds(space, a, b)?;
        result = result.checked_add(next)?;
    }
    Ok(result)
}
pub fn wire_cost_bounds(graph: &Graph) -> Result<CostInterval> {
    graph.validate()?;
    bounds_for_sites(
        graph.space(),
        graph
            .edges()
            .filter(|(_, e)| e.kind == crate::EdgeKind::Transport)
            .map(|(_, e)| {
                (
                    graph.node(e.endpoints[0]).unwrap().site,
                    graph.node(e.endpoints[1]).unwrap().site,
                )
            }),
    )
}
