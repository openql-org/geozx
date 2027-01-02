// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2027 OpenQL Project

//! Finite data of arithmetic tensor curves: closed orbits over primes, field covers, local
//! systems and Galois representations with their finite Euler products, and the local prices and
//! heights of matrices.
//!
//! The curve itself is a stack whose construction is not effective, and it is not
//! represented. Orbits are computed for abelian number fields, prices for matrices over
//! Z[1/2, exp(i pi/4)], the coefficients of Clifford+T diagrams, and valuations and heights
//! also for rational numbers and tensors.
//!
//! Heights, prices, and logarithms of absolute values are to the base two. Periods and times
//! of the flow are natural logarithms.
use crate::{Error, EvaluationLimits, Result, algebra::ring::PrimeField};

mod galois;
mod groupoid;
mod hodge;
mod local;
mod local_system;
mod monodromy;
mod prices;
mod rational;
mod unity;
pub use galois::GaloisRepresentation;
pub use groupoid::{ActionArrow, FiniteAction, FiniteGroup};
pub use hodge::{CircleSpectrum, CochainComplex, GramForm};
pub use local::{LocalNorm, RelativeError, prime_absolute_value, relative_error, residue};
pub use local_system::{LocalFactor, LocalSystem, PartialSum};
pub use monodromy::{ComplexEmbedding, Monodromy, diagram_traces};
pub use prices::{CutPrices, PlaceDivisors};
pub use rational::{
    PrimeValuation, ProjectiveHeight, absolute_value_product, prime_valuations, valuation,
};

/// An abelian number field F: the subfield of the n-th cyclotomic field fixed by a subgroup
/// of the units modulo n. By the Kronecker-Weber theorem every abelian number field occurs.
///
/// The sheets of the cover of the curve of F over that of Q are the embeddings of F, here
/// the cosets of the subgroup.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AbelianField {
    modulus: u32,
    /// Sorted cosets, ordered by their least units. The first contains the unit one.
    sheets: Vec<Vec<u32>>,
}
/// The orbit of the flow at one finite place v.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosedOrbit {
    prime: u32,
    inertia_orbits: Vec<Vec<usize>>,
}
/// One passage of the flow around a closed orbit, possibly after several rounds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Return {
    /// The rational prime p below the place.
    pub prime: u32,
    /// Position of the place in `AbelianField::orbits_over`.
    pub place: usize,
    /// The residue degree f, so that one round takes the time f log p.
    pub residue_degree: u32,
    /// The number j >= 1 of rounds.
    pub rounds: u32,
}
impl Return {
    /// The period log q of the orbit, in natural logarithms.
    pub fn period(&self) -> f64 {
        f64::from(self.residue_degree) * f64::from(self.prime).ln()
    }
    /// The time j log q.
    pub fn time(&self) -> f64 {
        f64::from(self.rounds) * self.period()
    }
    /// The factor (log q) q^(-j/2) of h(j log q) in the explicit formula.
    pub fn weight(&self) -> f64 {
        self.period() * (-self.time() / 2.).exp()
    }
}
impl ClosedOrbit {
    /// The rational prime p below the place.
    pub fn prime(&self) -> u32 {
        self.prime
    }
    /// The orbits of inertia on the sheets over the place. Flowing for the time log p moves
    /// each to the next one, and the last to the first.
    pub fn inertia_orbits(&self) -> &[Vec<usize>] {
        &self.inertia_orbits
    }
    /// The ramification index e.
    pub fn ramification(&self) -> u32 {
        self.inertia_orbits[0].len() as u32
    }
    /// The residue degree f.
    pub fn residue_degree(&self) -> u32 {
        self.inertia_orbits.len() as u32
    }
    /// The period log q = f log p, in natural logarithms.
    pub fn period(&self) -> f64 {
        f64::from(self.residue_degree()) * f64::from(self.prime).ln()
    }
}
fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b > 0 {
        (a, b) = (b, a % b);
    }
    a
}
fn product(a: u32, b: u32, modulus: u32) -> u32 {
    (u64::from(a) * u64::from(b) % u64::from(modulus)) as u32
}
/// The prime numbers up to `bound`.
fn primes(bound: u32) -> Vec<u32> {
    let mut composite = vec![false; bound as usize + 1];
    let mut primes = vec![];
    for prime in 2..=bound {
        if composite[prime as usize] {
            continue;
        }
        for multiple in (u64::from(prime).pow(2)..=u64::from(bound)).step_by(prime as usize) {
            composite[multiple as usize] = true;
        }
        primes.push(prime);
    }
    primes
}
impl AbelianField {
    /// The subfield of the `modulus`-th cyclotomic field fixed by exp(2 pi i / n) ->
    /// exp(2 pi i g / n) for all g in `fixing`, which must be units. A modulus above
    /// `max_modulus` is an evaluation limit.
    pub fn new(modulus: u32, fixing: &[u32], max_modulus: u32) -> Result<Self> {
        if modulus > max_modulus {
            return Err(Error::EvaluationLimit(Some("max_modulus")));
        }
        if modulus == 0 || fixing.iter().any(|&g| gcd(g, modulus) != 1) {
            return Err(Error::InvalidNumberField);
        }
        let mut member = vec![false; modulus as usize];
        let mut subgroup = vec![1 % modulus];
        member[subgroup[0] as usize] = true;
        let mut next = 0;
        while let Some(&x) = subgroup.get(next) {
            next += 1;
            for &g in fixing {
                let y = product(x, g, modulus);
                if !std::mem::replace(&mut member[y as usize], true) {
                    subgroup.push(y);
                }
            }
        }
        Ok(Self::from_subgroup(modulus, &subgroup))
    }
    fn from_subgroup(modulus: u32, subgroup: &[u32]) -> Self {
        let mut seen = vec![false; modulus as usize];
        let mut sheets = vec![];
        for x in 0..modulus {
            if seen[x as usize] || gcd(x, modulus) != 1 {
                continue;
            }
            let mut sheet: Vec<_> = subgroup.iter().map(|&h| product(x, h, modulus)).collect();
            sheet.sort_unstable();
            for &y in &sheet {
                seen[y as usize] = true;
            }
            sheets.push(sheet);
        }
        Self { modulus, sheets }
    }
    /// The field of rational numbers.
    pub fn rationals() -> Self {
        Self::from_subgroup(1, &[0])
    }
    /// The modulus n given for the field. It need not be the conductor.
    pub fn modulus(&self) -> u32 {
        self.modulus
    }
    /// The degree over Q, which is the number of sheets.
    pub fn degree(&self) -> usize {
        self.sheets.len()
    }
    /// The units modulo n that give the embedding of each sheet.
    pub fn sheets(&self) -> &[Vec<u32>] {
        &self.sheets
    }
    /// The sheet reached from `sheet` by a unit.
    fn act(&self, unit: u32, sheet: usize) -> usize {
        let image = product(unit, self.sheets[sheet][0], self.modulus);
        let found = self.sheets.iter().position(|s| s.contains(&image));
        found.expect("units permute the cosets")
    }
    /// Orbits of a list of units that is closed under products.
    fn orbits(&self, units: &[u32]) -> Vec<Vec<usize>> {
        let mut seen = vec![false; self.degree()];
        let mut orbits = vec![];
        for start in 0..self.degree() {
            if seen[start] {
                continue;
            }
            let mut orbit: Vec<_> = units.iter().map(|&u| self.act(u, start)).collect();
            orbit.sort_unstable();
            orbit.dedup();
            for &sheet in &orbit {
                seen[sheet] = true;
            }
            orbits.push(orbit);
        }
        orbits
    }
    /// The units of inertia at a prime, and a unit that lifts arithmetic Frobenius.
    fn decomposition(&self, prime: u32) -> Result<(Vec<u32>, u32)> {
        PrimeField::new(prime)?;
        let (mut tame, mut power) = (self.modulus, 1);
        while tame.is_multiple_of(prime) {
            tame /= prime;
            power *= prime;
        }
        let units = || self.sheets.iter().flatten().copied();
        let inertia = units().filter(|x| x % tame == 1 % tame).collect();
        let frobenius = units()
            .find(|x| x % tame == prime % tame && x % power == 1 % power)
            .expect("the Chinese remainder theorem gives a lift of Frobenius");
        Ok((inertia, frobenius))
    }
    /// The elements of the inertia group at a prime, numbered like the sheets. A number that is
    /// not prime is an `InvalidModulus`.
    pub fn inertia(&self, prime: u32) -> Result<Vec<usize>> {
        let (inertia, _) = self.decomposition(prime)?;
        Ok(self.orbits(&inertia).remove(0))
    }
    /// The element of a lift of arithmetic Frobenius at a prime, numbered like the sheets. At a
    /// ramified prime it is one of several lifts, which differ by inertia. A number that is not
    /// prime is an `InvalidModulus`.
    pub fn frobenius(&self, prime: u32) -> Result<usize> {
        let (_, frobenius) = self.decomposition(prime)?;
        Ok(self.act(frobenius, 0))
    }
    /// The closed orbits over a rational prime, one for each place, ordered by their least
    /// sheets. A number that is not prime is an `InvalidModulus`.
    pub fn orbits_over(&self, prime: u32) -> Result<Vec<ClosedOrbit>> {
        let (inertia, frobenius) = self.decomposition(prime)?;
        let mut waiting = self.orbits(&inertia);
        let mut places = vec![];
        while !waiting.is_empty() {
            let mut cycle = vec![waiting.remove(0)];
            loop {
                let next = self.act(frobenius, cycle[cycle.len() - 1][0]);
                let Some(at) = waiting.iter().position(|orbit| orbit.contains(&next)) else {
                    break;
                };
                cycle.push(waiting.remove(at));
            }
            places.push(ClosedOrbit {
                prime,
                inertia_orbits: cycle,
            });
        }
        Ok(places)
    }
    /// The sheets over each archimedean place, which the flow fixes: one sheet for a real
    /// place and two for a complex place.
    pub fn fixed_points(&self) -> Vec<Vec<usize>> {
        self.orbits(&[1 % self.modulus, self.modulus - 1])
    }
    /// All returns with q^j at most `bound`, ordered by prime, place, and number of rounds.
    /// The bound, plus the modulus for each prime, is charged to `max_work`.
    pub fn returns(&self, bound: u32, limits: EvaluationLimits) -> Result<Vec<Return>> {
        let mut work = limits.max_work;
        let mut charge = |amount: u32| -> Result<()> {
            work = work
                .checked_sub(amount as usize)
                .ok_or(Error::EvaluationLimit(Some("max_work")))?;
            Ok(())
        };
        charge(bound)?;
        let mut returns = vec![];
        for prime in primes(bound) {
            charge(self.modulus)?;
            for (place, orbit) in self.orbits_over(prime)?.iter().enumerate() {
                let residue_degree = orbit.residue_degree();
                for rounds in 1.. {
                    let norm = prime.checked_pow(residue_degree * rounds);
                    if norm.is_none_or(|q| q > bound) {
                        break;
                    }
                    returns.push(Return {
                        prime,
                        place,
                        residue_degree,
                        rounds,
                    });
                }
            }
        }
        Ok(returns)
    }
    /// The fiber product over the curve of Q of the covers of two fields L and E: the number
    /// of its components, which is the degree of the intersection of L and E, and the
    /// compositum LE that gives every component.
    pub fn fiber_product(&self, other: &Self, max_modulus: u32) -> Result<(usize, Self)> {
        let modulus = self.modulus / gcd(self.modulus, other.modulus);
        let modulus = modulus.checked_mul(other.modulus);
        let modulus = modulus.ok_or(Error::EvaluationLimit(None))?;
        if modulus > max_modulus {
            return Err(Error::EvaluationLimit(Some("max_modulus")));
        }
        let fixes = |field: &Self, x: u32| field.sheets[0].contains(&(x % field.modulus));
        let units = (0..modulus).filter(|&x| gcd(x, modulus) == 1);
        let subgroup: Vec<_> = units
            .filter(|&x| fixes(self, x) && fixes(other, x))
            .collect();
        let compositum = Self::from_subgroup(modulus, &subgroup);
        let components = self.degree() * other.degree() / compositum.degree();
        Ok((components, compositum))
    }
}
