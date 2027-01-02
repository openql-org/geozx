<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-->

# Categories, braids, links, and base change

This contract covers `category`, `topology`, `representation`, and the ring, group,
and polynomial modules of `algebra`. The pipeline is

```text
braid word --functor--> gate program --semantics--> exact matrix / ZX graph
     |                                                   |
  closure                                          quantum trace
     v                                                   v
link diagram --state sum--> Z[A, A^-1] --base change--> Z[1/2, zeta8] --> F_p
     |
     +--> knot group presentation --> counts of homomorphisms to S_n and SL_2(F_p)
```

## Categories

`Morphism`, `Monoidal`, `Dagger`, and `Functor` describe strict monoidal categories
by their operations. Contexts carry resource limits. `f.after(&g)` applies g first.
Rust does not prove the laws: tests check instances, and `preserves_composition` and
`preserves_tensor` check one pair of arrows. Implementations are

| Arrow | Object | PartialEq means |
| --- | --- | --- |
| Matrix | qubit count | equality of linear maps |
| Program | qubit count | equality of gate words and stored scalars |
| Braid | strand count | equality of braid words |
| LinearMap | number of factors of V = R^d | equality of linear maps over one ring |

`ProgramSemantics` is the functor from Program to Matrix through a ZX graph. Graph
itself is not an instance, because its objects depend on an explicit site registry.

## Braids

`Braid::new(n, word)` uses signed Artin generators from 1, in application order.
Strands run upwards. In sigma_i the strand at the left bottom end passes over the
other one. The dagger is the inverse. `Braid::braiding(a, b)` passes a strands over b.

`artin_action` labels strands by free-group words. The over strand keeps its label:

```text
sigma_i:    (x, y) -> (x y x^-1, x)
sigma_i^-1: (x, y) -> (y, y^-1 x y)
```

By Artin's theorem this action is faithful, so `is_equivalent` decides the word
problem. Reduced words may grow exponentially and are bounded by max_word.

## Link diagrams and groups

`LinkCrossing::arcs` lists arcs counterclockwise from the incoming under strand, with
an explicit sign. n crossings use the arc numbers 0..2n. A diagram is rejected unless
each arc leaves one crossing slot and enters one, and V + 2C faces verify that the code
lies on a sphere (V crossings, C connected pieces). Virtual links are therefore
invalid. Crossing-free circles are counted separately.

`wirtinger_group` has one generator per over-arc and one relator per crossing.
`artin_group` has the relators beta(x_i) x_i^-1. Both present the fundamental group
of the complement of the closure. Isomorphism of presentations is undecidable in
general and is not offered; `count_symmetric_homomorphisms` counts homomorphisms to a
symmetric group exactly by bounded enumeration. Equal counts do not prove isomorphism.

`count_sl2_homomorphisms` does the same for SL_2(F_p), where one unit of `max_work` is one
matrix product. The count is the number of F_p-points of the representation scheme
Hom(G, SL_2). It is neither the number of conjugacy classes nor a point count of the
character variety. Listing the group is included in the work of both counts.

## Bracket and Jones polynomial

```text
< crossing > = A < A smoothing > + A^-1 < B smoothing >
< circle with L > = (-A^2 - A^-2) < L >,   < circle > = 1
V(L) = (-A^3)^(-writhe) <L>  at t = A^-4
```

`kauffman_bracket` enumerates all 2^n states within max_work. `jones_polynomial`
returns a polynomial in q = t^(1/2), since links with an even number of components
have half-integral exponents in t. The right-handed trefoil gives t + t^3 - t^4.
Different polynomials distinguish links; equal ones do not identify them. The empty
link has no normalized bracket and is an error.

## Yang-Baxter representations

`YangBaxterOperator::new` checks both inverse laws and the braid relation with a
caller-supplied equality. `BraidRepresentation` then maps braids into any monoidal
category whose objects are counts.

- `kauffman(k)` is R = A + A^-1 U at A = exp(i*pi*k/4), where U is the Temperley-Lieb
  generator with middle block [[-A^2, 1], [1, -A^-2]]. Its first and last rows vanish.
- `bell` is exp(i*pi/4 X (x) Y) as a Clifford program. X (x) Y on adjacent pairs
  anticommutes and squares to one, which implies the braid relation.

`kauffman_trace` weights each strand by diag(-A^2, -A^-2). The result is the bracket
of the closure times -A^2 - A^-2. This vanishes at odd k, where the trace alone does
not determine the normalized bracket. Full Jones polynomials and representations at
other roots of unity, such as Fibonacci anyons, need larger coefficient rings.

## Linear maps and solutions over finite fields

`LinearMap<R>` maps between tensor powers of V = R^d for any `Ring` and any d >= 1.
Components are row-major, with outputs before inputs and the left factor most
significant. `LinearContext` fixes the ring, d, and `EvaluationLimits`: `max_edges` bounds
tensor factors, `max_entries` components, and `max_work` ring multiplications. Combining
maps over different rings or dimensions returns BoundaryTypeMismatch.

- `YangBaxterOperator::swap` is the symmetry of V (x) V. It is not a crossing: the trace
  of a braid is d to the number of components of its closure, computed in R. Over F_2
  with d = 2 this is zero.
- `YangBaxterOperator::over_field` computes the inverse over a prime field. A singular map
  returns InvalidUnit even if it satisfies the braid relation.
- `change_basis` conjugates by g (x) g for one g in GL(V), which preserves the relation.
- `flattening_profile` gives the ranks of T^{ij}_{kl} flattened as ij|kl, ik|jl, il|jk. They
  are invariant under `change_basis`, bound tensor rank from below, and need not separate
  orbits. The identity has (d^2, 1, d^2) and the swap (d^2, d^2, 1).

`binary_yang_baxter_census` examines all 2^16 matrices for d = 2 over F_2. Bit 4i + j of a
mask is entry (i, j). It returns the invertible solutions in increasing order and their
orbits under GL_2(F_2), each with its least mask as representative. There are 20160
invertible matrices, 49 solutions, and 18 orbits. A budget below 2^16 is an error, so there
are no partial results. These are counts for this field, dimension, and group only. They
do not classify solutions over other fields, and an entry pattern of zeros and ones need
not solve the relation in characteristic zero.

## Khovanov homology

`khovanov_homology` returns the bigraded dimensions over a prime field from the cube of
smoothings with the algebra F_p[x]/(x^2). A state with k B-smoothings has homological
degree k - n_- and quantum degree deg + k + n_+ - 2 n_-, where v+ and v- have degrees 1
and -1. The unknot therefore has dimension one in degrees (0,1) and (0,-1).
`euler_characteristic` is (q + 1/q) V at t^(1/2) = -q for the Jones polynomial V.

Dimensions depend on the prime when the integral homology has torsion. The right-handed
trefoil has total dimension 4 for odd p and 6 for p = 2. The computation uses all 2^n
smoothings and sparse elimination, bounded by `max_work`. Integral homology is not
computed directly.

## Base change

`Ring` supplies exact operations. `specialize` applies the homomorphism from
Z[A, A^-1] fixed by a unit of the target ring, after checking its inverse.
`CyclotomicRing` is the ZX coefficient ring, `RationalField` is Q, and `PrimeField` is F_p for
p < 2^32.
`PrimeField::reduce` maps Z[1/2, zeta8] to F_p for a chosen root r with r^4 = -1,
which exists exactly when p = 1 mod 8. Different roots correspond to different prime
ideals above p. Reduction in stages agrees with direct specialization.

This is the present interface to arithmetic questions about tensors and invariants:
one integral object with compatible values at roots of unity and at primes. Counts of
homomorphisms to finite groups are the analogous finite data for knot groups. The
elementary cut-rank part of arithmetic tensor geometry has its own
[contract](arithmetic-tensor.md). The modules do not implement or claim the general theory,
number fields beyond Q(zeta8), extensions of F_p, lifts modulo prime powers, tensor rank,
or point counts of general schemes. The finite counts above are exhaustive enumerations.

## Limits and validation

Limits are inclusive, and exhaustion returns TopologyLimit; coefficient overflow
returns ArithmeticOverflow. Constructors validate before returning a value. `TopologyLimits`
defaults to 64 strands, 4096 crossings, 100000 letters in one free-group word, and 100000000
work units.

Tests compare Jones polynomials with published values for the Hopf link, both trefoils,
the figure-eight knot, and the (2,5) torus knot. Seeded random braids check Markov
moves, mirrors, agreement between the state sum and the quantum trace at all eighth
roots of unity, and agreement of the two group presentations. Hexagon and naturality
identities use the exact braid word decision. Homology
tests use the published integral groups of the Hopf link and trefoil, Markov moves,
mirror duality, and the Euler characteristic. The census is compared with the braid relation
written as index sums and with general arithmetic over F_2. Orbits are recomputed by general
basis changes and checked with the orbit-stabilizer theorem. SL_2 counts are compared with
group orders, commuting pairs in finite groups, both group presentations, and SL_2(F_2) = S_3.
These results have no Lean proofs.

```sh
cargo run --example braid_to_jones
cargo run --example yang_baxter_census
```
