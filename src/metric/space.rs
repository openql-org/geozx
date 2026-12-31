// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Euclidean spaces with registered sites. A site keeps its identity: two sites with equal
//! coordinates are different.
use crate::{Error, Result};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SiteId(pub(crate) u64);
impl SiteId {
    pub fn index(self) -> u64 {
        self.0
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Point {
    coordinates: Vec<f64>,
}
impl Point {
    pub fn new(coordinates: Vec<f64>) -> Result<Self> {
        if coordinates.iter().any(|x| !x.is_finite()) {
            return Err(Error::NonFiniteCoordinate);
        }
        Ok(Self { coordinates })
    }
    pub fn coordinates(&self) -> &[f64] {
        &self.coordinates
    }
}

/// Site identity is independent of coordinate equality. Dimension zero has one site.
#[derive(Debug, Clone, PartialEq)]
pub struct EuclideanSpace {
    dimension: usize,
    sites: BTreeMap<SiteId, Point>,
    next_id: u64,
}
impl EuclideanSpace {
    pub fn new(dimension: usize) -> Self {
        let mut sites = BTreeMap::new();
        if dimension == 0 {
            sites.insert(
                SiteId(0),
                Point {
                    coordinates: vec![],
                },
            );
        }
        Self {
            dimension,
            sites,
            next_id: if dimension == 0 { 1 } else { 0 },
        }
    }
    /// Union compatible site registries by identity; equal coordinates never merge IDs.
    pub fn merged(&self, other: &Self) -> Result<Self> {
        self.validate()?;
        other.validate()?;
        if self.dimension != other.dimension {
            return Err(Error::SpaceMismatch);
        }
        let mut result = self.clone();
        for (&id, point) in &other.sites {
            if result.sites.get(&id).is_some_and(|old| old != point) {
                return Err(Error::SpaceMismatch);
            }
            result.sites.insert(id, point.clone());
        }
        result.next_id = self.next_id.max(other.next_id);
        Ok(result)
    }
    pub fn dimension(&self) -> usize {
        self.dimension
    }
    pub fn standard_site(&self) -> Option<SiteId> {
        (self.dimension == 0).then_some(SiteId(0))
    }
    pub fn site(&self, id: SiteId) -> Result<&Point> {
        self.sites.get(&id).ok_or(Error::UnknownSite)
    }
    pub fn sites(&self) -> impl Iterator<Item = (SiteId, &Point)> {
        self.sites.iter().map(|(&id, p)| (id, p))
    }
    pub fn add_site(&mut self, point: Point) -> Result<SiteId> {
        if point.coordinates.len() != self.dimension {
            return Err(Error::DimensionMismatch {
                expected: self.dimension,
                actual: point.coordinates.len(),
            });
        }
        if self.dimension == 0 {
            return Err(Error::ZeroDimensionalSite);
        }
        let next = self
            .next_id
            .checked_add(1)
            .ok_or(Error::ArithmeticOverflow)?;
        let id = SiteId(self.next_id);
        self.sites.insert(id, point);
        self.next_id = next;
        Ok(id)
    }
    /// Stable Euclidean norm using hypot, with explicit f64 range failure.
    pub fn distance(&self, a: SiteId, b: SiteId) -> Result<f64> {
        let a = self.site(a)?;
        let b = self.site(b)?;
        let mut distance: f64 = 0.0;
        for (&x, &y) in a.coordinates.iter().zip(&b.coordinates) {
            distance = distance.hypot(x - y);
            if !distance.is_finite() {
                return Err(Error::GeometryOverflow);
            }
        }
        Ok(distance)
    }
    /// Canonical isometric embedding R^k -> R^n by appending zeros.
    /// Keeps every site ID and never merges sites with equal coordinates.
    pub fn isometric_embed(&self, dimension: usize) -> Result<Self> {
        self.validate()?;
        if dimension < self.dimension {
            return Err(Error::InvalidEmbeddingDimension {
                source: self.dimension,
                target: dimension,
            });
        }
        let mut embedded = self.clone();
        embedded.dimension = dimension;
        for point in embedded.sites.values_mut() {
            point.coordinates.resize(dimension, 0.0);
        }
        Ok(embedded)
    }
    pub fn validate(&self) -> Result<()> {
        for p in self.sites.values() {
            if p.coordinates.len() != self.dimension {
                return Err(Error::DimensionMismatch {
                    expected: self.dimension,
                    actual: p.coordinates.len(),
                });
            }
            if p.coordinates.iter().any(|x| !x.is_finite()) {
                return Err(Error::NonFiniteCoordinate);
            }
        }
        if self.dimension == 0 && (self.sites.len() != 1 || !self.sites.contains_key(&SiteId(0))) {
            return Err(Error::ZeroDimensionalSite);
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "../../tests/unit/space.rs"]
pub(crate) mod tests;
