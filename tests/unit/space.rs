// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

use super::*;

#[test]
fn exhausted_site_ids_fail_without_inserting_a_site() {
    let mut space = EuclideanSpace::new(1);
    space.next_id = u64::MAX;
    let before = space.clone();
    assert_eq!(
        space.add_site(Point::new(vec![0.]).unwrap()),
        Err(Error::ArithmeticOverflow)
    );
    assert_eq!(space, before);
}
#[test]
fn validate_rejects_corrupted_coordinates() {
    let mut space = EuclideanSpace::new(1);
    let site = space.add_site(Point::new(vec![0.]).unwrap()).unwrap();
    space.sites.get_mut(&site).unwrap().coordinates.push(1.);
    assert_eq!(
        space.validate(),
        Err(Error::DimensionMismatch {
            expected: 1,
            actual: 2
        })
    );
    space.sites.get_mut(&site).unwrap().coordinates = vec![f64::INFINITY];
    assert_eq!(space.validate(), Err(Error::NonFiniteCoordinate));
}
#[test]
fn zero_dimension_requires_exactly_the_standard_site() {
    let mut space = EuclideanSpace::new(0);
    space.sites.clear();
    assert_eq!(space.validate(), Err(Error::ZeroDimensionalSite));
    space.sites.insert(SiteId(1), Point::new(vec![]).unwrap());
    assert_eq!(space.validate(), Err(Error::ZeroDimensionalSite));
    space.sites.insert(SiteId(0), Point::new(vec![]).unwrap());
    assert_eq!(space.validate(), Err(Error::ZeroDimensionalSite));
}

pub(crate) fn invalid_space() -> EuclideanSpace {
    let mut space = EuclideanSpace::new(1);
    space.sites.insert(SiteId(0), Point::new(vec![]).unwrap());
    space
}
