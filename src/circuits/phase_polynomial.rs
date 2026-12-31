// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

//! Sums of parity phases: third-order reduction and synthesis with CNOT gates.
use crate::{RationalPhase as P, Result, circuit::Gate};
use std::collections::{BTreeMap, BTreeSet};

/// A parity as a little-endian bit vector.
pub(crate) type Bits = Vec<u64>;
pub(crate) fn unit(length: usize, i: usize) -> Bits {
    let mut bits = vec![0; length.div_ceil(64)];
    bits[i / 64] |= 1 << (i % 64);
    bits
}
pub(crate) fn bit(bits: &[u64], i: usize) -> bool {
    bits[i / 64] >> (i % 64) & 1 == 1
}
pub(crate) fn add(target: &mut [u64], source: &[u64]) {
    for (a, b) in target.iter_mut().zip(source) {
        *a ^= b;
    }
}
fn support(bits: &[u64], length: usize) -> Vec<usize> {
    (0..length).filter(|&i| bit(bits, i)).collect()
}
fn first(bits: &[u64]) -> Option<usize> {
    let word = bits.iter().position(|&w| w != 0)?;
    Some(64 * word + bits[word].trailing_zeros() as usize)
}

/// Row echelon form with every pivot column cleared in the other rows.
#[derive(Clone, Default)]
struct Echelon(Vec<(usize, Bits)>);
impl Echelon {
    fn reduce(&self, row: &mut [u64]) {
        for (pivot, basis) in &self.0 {
            if bit(row, *pivot) {
                add(row, basis);
            }
        }
    }
    fn insert(&mut self, mut row: Bits) {
        self.reduce(&mut row);
        if let Some(pivot) = first(&row) {
            for (_, other) in &mut self.0 {
                if bit(other, pivot) {
                    add(other, &row);
                }
            }
            self.0.push((pivot, row));
        }
    }
    /// A vector orthogonal to every row with odd overlap with the functional.
    fn separate(&self, mut functional: Bits, length: usize) -> Option<Bits> {
        self.reduce(&mut functional);
        let free = first(&functional)?;
        let mut y = unit(length, free);
        for (pivot, row) in &self.0 {
            if bit(row, free) {
                add(&mut y, &unit(length, *pivot));
            }
        }
        Some(y)
    }
}

/// Remaining elementary operations of a search that may stop early.
pub(crate) struct Budget(pub usize);
impl Budget {
    pub fn spend(&mut self, cost: usize) -> bool {
        let left = self.0.checked_sub(cost);
        self.0 = left.unwrap_or(0);
        left.is_some()
    }
}

/// Columns of coordinates in a basis chosen among the parities.
fn coordinates(parities: &[Bits]) -> (Vec<Bits>, Vec<Bits>) {
    let mut echelon: Vec<(usize, Bits, Bits)> = vec![];
    let mut basis = vec![];
    let mut columns = vec![];
    for parity in parities {
        let mut rest = parity.clone();
        let mut column = vec![0; parities.len().div_ceil(64)];
        for (pivot, row, combination) in &echelon {
            if bit(&rest, *pivot) {
                add(&mut rest, row);
                add(&mut column, combination);
            }
        }
        if let Some(pivot) = first(&rest) {
            // The new row equals the parity plus the rows subtracted from it.
            let new = unit(parities.len(), basis.len());
            add(&mut column, &new);
            echelon.push((pivot, rest, column));
            basis.push(parity.clone());
            columns.push(new);
        } else {
            columns.push(column);
        }
    }
    (basis, columns)
}
/// Keep one copy of each nonzero column that occurs an odd number of times.
fn odd_columns(columns: impl IntoIterator<Item = Bits>) -> Vec<Bits> {
    let mut kept = BTreeSet::new();
    for column in columns {
        if first(&column).is_some() && !kept.remove(&column) {
            kept.insert(column);
        }
    }
    kept.into_iter().collect()
}
/// Remove columns i and j, or column i alone, or return None if that is not possible.
///
/// Let z be the sum of the columns, or column i. In coordinates where z is a unit vector
/// e_p, adding z to the columns selected by y, and once more as a new column if |y| is
/// odd, keeps every triple overlap modulo two iff the products of rows b, c != p,
/// including b = c, have even overlap with y.
fn step(
    columns: &[Bits],
    rows: usize,
    (i, j): (usize, Option<usize>),
    budget: &mut Budget,
) -> Option<Vec<Bits>> {
    let mut z = columns[i].clone();
    if let Some(j) = j {
        add(&mut z, &columns[j]);
    }
    let m = columns.len();
    let words = m.div_ceil(64);
    let p = first(&z)?;
    if !budget.spend(rows.saturating_mul(m)) {
        return None;
    }
    let mut table = vec![vec![0; words]; rows];
    for (j, column) in columns.iter().enumerate() {
        for (b, row) in table.iter_mut().enumerate() {
            // Subtract z times row p, which clears z outside coordinate p.
            let value = bit(column, b) ^ (b != p && bit(&z, b) && bit(column, p));
            row[j / 64] |= u64::from(value) << (j % 64);
        }
    }
    let mut constraints = Echelon::default();
    for b in (0..rows).filter(|&b| b != p) {
        for c in (b..rows).filter(|&c| c != p) {
            if !budget.spend((constraints.0.len() + 1) * words) {
                return None;
            }
            let product = table[b].iter().zip(&table[c]).map(|(x, y)| x & y);
            constraints.insert(product.collect());
        }
    }
    let ones = (0..m).fold(vec![0; words], |mut ones, j| {
        add(&mut ones, &unit(m, j));
        ones
    });
    let mut functional = unit(m, i);
    match j {
        // Columns i and j become equal and cancel.
        Some(j) => add(&mut functional, &unit(m, j)),
        // Column i becomes zero, or cancels the new column.
        None => add(&mut functional, &ones),
    }
    let mut even = constraints.clone();
    even.insert(ones);
    let y = even.separate(functional.clone(), m);
    let y = y.or_else(|| constraints.separate(functional, m))?;
    let mut changed: Vec<Bits> = columns.to_vec();
    for (j, column) in changed.iter_mut().enumerate() {
        if bit(&y, j) {
            add(column, &z);
        }
    }
    if y.iter().map(|w| w.count_ones()).sum::<u32>() % 2 == 1 {
        changed.push(z.clone());
    }
    Some(odd_columns(changed))
}
/// Reduce the number of parities with phase pi/4, up to Clifford phases. The flag is
/// false if the budget ended the search; the result is valid in either case.
fn reduce_columns(parities: &[Bits], budget: &mut Budget) -> (Vec<Bits>, bool) {
    let m = parities.len();
    if !budget.spend(m.saturating_mul(m).saturating_mul(m.div_ceil(64))) {
        return (parities.to_vec(), false);
    }
    let (basis, mut columns) = coordinates(parities);
    // Independent parities cannot be reduced.
    'search: while columns.len() > basis.len() {
        for i in 0..columns.len() {
            for j in std::iter::once(None).chain((i + 1..columns.len()).map(Some)) {
                if let Some(next) = step(&columns, basis.len(), (i, j), budget) {
                    columns = next;
                    continue 'search;
                }
                if budget.0 == 0 {
                    break 'search;
                }
            }
        }
        break;
    }
    let restored = columns.iter().map(|column| {
        let mut parity = vec![0; parities.first().map_or(0, Vec::len)];
        for i in support(column, basis.len()) {
            add(&mut parity, &basis[i]);
        }
        parity
    });
    (restored.collect(), budget.0 > 0)
}

/// Phases on parities of `width` wires, in units of pi. Parities are distinct.
pub(crate) type Phases = BTreeMap<Bits, P>;

/// Bound for expanding every parity into monomials up to the given degree.
pub(crate) fn monomials(phases: &Phases, width: usize, degree: u32) -> usize {
    let size = |parity: &Bits| {
        parity
            .iter()
            .map(|w| w.count_ones() as usize)
            .sum::<usize>()
    };
    let terms = phases.keys().map(|p| size(p).saturating_pow(degree));
    terms.fold(0, |sum, terms| {
        sum.saturating_add(width).saturating_add(terms)
    })
}
/// Rewrite the multiples of pi/4 with fewer odd ones. The function is unchanged for all
/// inputs: the exact difference is Clifford and is added as phases on one or two wires.
pub(crate) fn reduce(phases: &Phases, width: usize, budget: &mut Budget) -> Result<(Phases, bool)> {
    if !budget.spend(monomials(phases, width, 2)) {
        return Ok((phases.clone(), false));
    }
    let mut result = Phases::new();
    // sum_j w_j parity_j(x) = sum l_a x_a - 2 sum q_ab x_a x_b + 4 (triples), modulo 8.
    let mut linear = vec![0i128; width];
    let mut quadratic: BTreeMap<(usize, usize), i128> = BTreeMap::new();
    let mut expand = |parity: &Bits, weight: i128| {
        let wires = support(parity, width);
        for (k, &a) in wires.iter().enumerate() {
            linear[a] += weight;
            for &b in &wires[k + 1..] {
                *quadratic.entry((a, b)).or_default() += weight;
            }
        }
    };
    let mut odd = vec![];
    for (parity, &phase) in phases {
        if 4 % phase.denominator() != 0 {
            result.insert(parity.clone(), phase);
            continue;
        }
        let weight = phase.numerator() * (4 / phase.denominator());
        expand(parity, weight);
        if weight % 2 != 0 {
            odd.push(parity.clone());
        }
    }
    let (columns, complete) = reduce_columns(&odd, budget);
    for column in &columns {
        expand(column, -1);
    }
    let mut insert = |parity: Bits, weight: i128| -> Result<()> {
        let sum = result.get(&parity).copied().unwrap_or(P::ZERO);
        result.insert(parity, sum.checked_add(P::new(weight, 4)?)?);
        Ok(())
    };
    for column in columns {
        insert(column, 1)?;
    }
    for ((a, b), q) in quadratic {
        // The remaining q is even, and -2q x_a x_b = -q (x_a + x_b - (x_a xor x_b)).
        if q.rem_euclid(4) != 0 {
            linear[a] -= q;
            linear[b] -= q;
            let mut parity = unit(width, a);
            add(&mut parity, &unit(width, b));
            insert(parity, q)?;
        }
    }
    for (a, weight) in linear.into_iter().enumerate() {
        insert(unit(width, a), weight.rem_euclid(8))?;
    }
    result.retain(|_, phase| *phase != P::ZERO);
    Ok((result, complete))
}

/// Whether two sums of parity phases agree on every input, without using how either sum
/// was found. After equal parities cancel, the remaining phases must be multiples of
/// pi/4 whose linear, quadratic, and cubic coefficients vanish modulo 8, 4, and 2.
/// For other phases on distinct parities the answer false can be too strict.
pub(crate) fn equal(first: &Phases, second: &Phases, width: usize) -> Result<bool> {
    let mut difference = first.clone();
    for (parity, phase) in second {
        let sum = difference.entry(parity.clone()).or_default();
        *sum = sum.checked_add(phase.negated())?;
    }
    let mut coefficients: BTreeMap<[usize; 3], i128> = BTreeMap::new();
    for (parity, phase) in difference {
        if 4 % phase.denominator() != 0 {
            return Ok(false);
        }
        let weight = phase.numerator() * (4 / phase.denominator());
        let wires = support(&parity, width);
        // Repeated indices stand for monomials of lower degree.
        for (k, &a) in wires.iter().enumerate().filter(|_| weight != 0) {
            for (l, &b) in wires.iter().enumerate().skip(k) {
                let last = if l == k { &wires[k..=k] } else { &wires[l..] };
                for &c in last {
                    *coefficients.entry([a, b, c]).or_default() += weight;
                }
            }
        }
    }
    let modulus = |[a, b, c]: [usize; 3]| {
        if a == c {
            8
        } else if b == c {
            4
        } else {
            2
        }
    };
    let mut terms = coefficients.into_iter();
    Ok(terms.all(|(key, value)| value % modulus(key) == 0))
}

struct Branch {
    parities: Vec<(Bits, P)>,
    /// The wire that receives CNOT gates, if every parity contains it.
    target: Option<usize>,
}
/// Apply every phase and then the invertible linear map whose row q is output q.
///
/// Parities are expressed in the current wire values. They are split recursively by the
/// wire on which most of them agree, and a wire contained in a whole branch is added to
/// the target once for all of its parities. None means that the budget is exhausted.
pub(crate) fn synthesize(
    phases: &Phases,
    mut map: Vec<Bits>,
    budget: &mut Budget,
) -> Option<Vec<Gate>> {
    let n = map.len();
    // Elimination needs at most n^2 row additions.
    let elimination = n.saturating_pow(2).saturating_mul(n.div_ceil(64));
    if !budget.spend(elimination) {
        return None;
    }
    let mut gates = vec![];
    let mut stack = vec![Branch {
        parities: phases
            .iter()
            .map(|(p, &phase)| (p.clone(), phase))
            .collect(),
        target: None,
    }];
    while let Some(mut branch) = stack.pop() {
        branch.parities.retain(|(parity, phase)| {
            let single = parity.iter().map(|w| w.count_ones()).sum::<u32>() == 1;
            let wire = first(parity).filter(|_| single);
            gates.extend(wire.map(|qubit| Gate::ZPhase {
                qubit,
                phase: *phase,
            }));
            !single
        });
        let size = branch.parities.len();
        if !budget.spend((size + 1).saturating_mul(n)) {
            return None;
        }
        let count = |j: usize| branch.parities.iter().filter(|(p, _)| bit(p, j)).count();
        let counts: Vec<_> = (0..n).map(count).collect();
        // Distinct parities differ on some wire, so only one is left without a split.
        let split = (0..n).filter(|&j| 0 < counts[j] && counts[j] < size);
        let split = split.max_by_key(|&j| counts[j].max(size - counts[j]));
        let shared = |j: &usize| size > 0 && counts[*j] == size;
        let target = branch.target.filter(shared);
        let target = target.or_else(|| (0..n).find(shared).filter(|_| split.is_none()));
        let control = target.and_then(|t| (0..n).find(|j| *j != t && shared(j)));
        if let (Some(target), Some(control)) = (target, control) {
            gates.push(Gate::Cnot { control, target });
            stack.push(Branch {
                target: Some(target),
                ..branch
            });
            // Parity bits transform dually to the wire values.
            let pending = stack.iter().map(|b| b.parities.len()).sum::<usize>();
            if !budget.spend(pending + n) {
                return None;
            }
            let parities = stack.iter_mut().flat_map(|b| &mut b.parities);
            for row in parities.map(|(parity, _)| parity).chain(&mut map) {
                if bit(row, target) {
                    row[control / 64] ^= 1 << (control % 64);
                }
            }
        } else if let Some(wire) = split {
            let halves = branch.parities.into_iter().partition(|(p, _)| bit(p, wire));
            let (ones, zeros): (Vec<_>, Vec<_>) = halves;
            stack.push(Branch {
                parities: ones,
                target: target.or(Some(wire)),
            });
            stack.push(Branch {
                parities: zeros,
                target,
            });
        }
    }
    gates.extend(linear_circuit(map));
    Some(gates)
}
/// CNOT gates for an invertible binary map; the shorter of row and column elimination.
fn linear_circuit(rows: Vec<Bits>) -> Vec<Gate> {
    let n = rows.len();
    let mut columns = vec![vec![0; n.div_ceil(64)]; n];
    for (r, row) in rows.iter().enumerate() {
        for c in support(row, n) {
            add(&mut columns[c], &unit(n, r));
        }
    }
    let gate = |(control, target)| Gate::Cnot { control, target };
    let by_rows = eliminate(rows);
    let by_columns = eliminate(columns);
    if by_columns.len() < by_rows.len() {
        // The transposed factors apply in the opposite order.
        by_columns.into_iter().map(|(c, t)| gate((t, c))).collect()
    } else {
        by_rows.into_iter().rev().map(gate).collect()
    }
}
/// Row additions (source, destination) that reduce an invertible matrix to the identity.
fn eliminate(mut rows: Vec<Bits>) -> Vec<(usize, usize)> {
    let n = rows.len();
    let mut additions = vec![];
    for column in 0..n {
        if !bit(&rows[column], column) {
            let pivot = (column + 1..n).find(|&r| bit(&rows[r], column));
            // Invertibility gives a pivot below the diagonal.
            additions.extend(pivot.map(|source| {
                let row = rows[source].clone();
                add(&mut rows[column], &row);
                (source, column)
            }));
        }
        for destination in 0..n {
            if destination != column && bit(&rows[destination], column) {
                let row = rows[column].clone();
                add(&mut rows[destination], &row);
                additions.push((column, destination));
            }
        }
    }
    additions
}

#[cfg(test)]
#[path = "../../tests/unit/phase_polynomial.rs"]
mod tests;
