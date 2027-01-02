<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-->

# Shared labels and two-error bounds

`arithmetic_tensor` covers the elementary, cut-rank part of arithmetic tensor geometry:
products of placed shared labels, their weighted length, and the ranks that remain after an
error divisible by a power of two and an error small in the real norm. The definitions of
labels, weights, and the two errors follow
[Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026),
Sections 1 and 2. The proof below is self-contained.

## Objects

- `SharedLabel` is the tensor sum_j e_j (x) ... (x) e_j of a given dimension d with one axis
  at each listed site. Two sites give a wire; more give a copied index.
- `LabelProduct` is a tensor product Y of independent labels. Its axes follow the labels,
  then the sites of each label. A site may occur several times.
- `cut_rank` is the product of the dimensions of the labels with axes on both sides. After
  removing zero rows and columns the flattening is an all-ones matrix tensored with an
  identity, so this rank is the same over every field.
- `weighted_length` is w(Y), the sum over labels of Delta log2(d), where Delta is half the
  perimeter of the convex hull of the sites. For two sites it is the distance, so for wires
  w(Y) is the transport cost. Above dimension two, labels with more than two distinct sites
  return DimensionMismatch.

In dimensions one and two, w(Y) equals the [cut-rank functional](spectrum.md) of Y: the
normalized average width of a planar convex set is half its perimeter, by Cauchy's formula.

## Two errors

Let Y = Z + G + E, where 2^b Z is integral, G is divisible by 2^q, and x = |E| / |Y| < 1 in
the Frobenius norm. `two_error_bound` takes Z and G, computes E exactly, and reports the
least b, the greatest q, and x^2. Components must be rational, hence dyadic; others return
UnsupportedCoefficient. Across every cut,

```text
rank(Z) >= rank(Y) (1 - x^2) (q - log2(1 + x / sqrt(1 - x^2))) / (q + b).
```

If G = 0 the last factor is one. If q = 0 or the expression is negative, the reported ratio
is zero and the bound is empty.

Proof. Let r be the rank of the flattening of Y, which is J (x) 1_r for an all-ones matrix J
after deleting zero rows and columns. The copies of rows and columns partition the entries
into r by r blocks on which Y is the identity. By averaging, one block has |E'|^2 <= x^2 r. On
it put M = 1 - E' = Z' + G', and let s be the rank of M. Then r - s <= |1 - M|^2 <= x^2 r, so
s >= (1 - x^2) r. Let R be the rank of Z', and assume R < s, since otherwise the claim holds.
Some s by s minor of M is nonzero. Expanding it in rows of Z' and G', every nonzero term uses
at most R rows of Z', so the minor is a multiple of 2^(q s - (q + b) R). Let P be the
projection to the row space of M. Then M = P - E' P, so |M| <= sqrt(s) + x sqrt(r), which is
at most sqrt(s) (1 + x / sqrt(1 - x^2)). By Hadamard's inequality and the inequality of means,
the minor is at most (1 + x / sqrt(1 - x^2))^s. Comparing logarithms proves the claim. For
G = 0, Z' = M has rank s.

Both errors matter together. For L = 2^l, the matrix [[1, L], [1/L, 1]] has rank one and
differs from the identity by -L above the diagonal and -1/L below it. The bound for its rank
tends to one.

`functional_lower_bound` integrates the bound over cuts. For a ratio k > 0 the functional of
Z is at least w(Y) + D log2(k), where D is half the perimeter of the hull of all sites.

## Limits of the claims

- These are bounds on cut ranks. If Z is a sum of several products of wires, its cut ranks
  do not bound the cost of one summand: ranks add, and the largest rank can change from cut
  to cut. The spectral functionals that handle sums are not implemented.
- Asymptotic restriction, tensor powers, spectral points, flats, field traces, and other
  primes than two for the divisible error are not implemented. For matrices, the
  [arithmetic curve contract](arithmetic-curve.md) compares prices at all places of one
  number field.
- Ranks, b, and q are exact. Lengths, logarithms, x^2, and the bounds are f64 estimates, not
  outward-rounded certificates.
- `EvaluationLimits` bounds dense components as in [placed networks](tensor-network.md).

## Validation

Tests compare cut ranks with elimination in characteristic zero and over F_2, weighted
lengths with the functional and with elementary polygons, and wires with network costs.
The bound is attained by a truncated diagonal, approached by the matrix above, and checked
on every cut of seeded random splittings. A purely even error keeps the full rank, as
reduction modulo two shows. These results have no Lean proofs.

```sh
cargo run --example two_error_bound
```
