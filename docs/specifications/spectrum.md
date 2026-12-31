<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Explicit state cut ranks and geometric evaluation

## State families and exact arithmetic

BinaryMatrix stores a bounded row-major matrix over GF(2). Construction rejects
non-binary entries and inconsistent shapes. Rank uses independent XOR row
elimination, with no numerical pivots. RankLimits bounds entries and nominal
elimination work; overflow or an exceeded budget gives RankLimit.

CutState has validated, nonzero families only:

- graph_state takes a symmetric binary adjacency matrix with zero diagonal.
  For a cut A|B, log2 of complex flattening rank is rank_GF(2)(adjacency[A,B]).
  The graph-state identity is Equation (48) in
  [Hein, Eisert, Briegel, arXiv:quant-ph/0307130v7](https://arxiv.org/html/quant-ph/0307130v7).
- css_state takes a full-row-rank generator G with h rows and defines
  `sum_{x in GF(2)^h} |x G>`. Its exact cut log-rank is
  `rank(G_A) + rank(G_B) - h`. Dependent generators are rejected.

For the CSS identity, local projections have dimensions rA and rB. Their kernels
inside the h-dimensional code have dimensions h-rA and h-rB and intersect only
in zero. The support partitions into disjoint all-one rectangular blocks
indexed by their quotient, whose dimension is rA+rB-h. Each block has complex
rank one. This yields the formula without approximate matrix rank calculations.

No generic ZX graph or arbitrary tensor is silently classified as either family. Both
constructors define nonzero states, so log(0) is outside the input domain. Other tensors enter
through `PlacedState::from_network`, which tabulates exact ranks of all cuts, or
`PlacedState::from_tensor`; see [placed tensor networks](tensor-network.md). Their ranks need
not be powers of two: `log2_cut_rank` then returns InvalidCut, and `log2_cut_rank_estimate`
rounds the logarithm of the exact rank to f64. General complex tensor rank remains
unsupported. Global nonzero normalization does not change these state-family cut ranks.

## Placement and directional integration

PlacedState associates each ordered tensor factor with an explicit SiteId in a
validated EuclideanSpace. Repeated sites and coincident distinct sites are allowed.
The model retains their identities; geometric cuts move all factors at identical
computed projections together.

projection_integral computes `I(g)=integral log2 rank(A(g,t)|B(g,t)) dt` by sorting
projections and summing each distinct projection gap times its exact cut log-rank.
Trivial cuts contribute zero. Directions need not be normalized; finite f64
projection and length arithmetic is explicitly approximate. Coordinates are
translated by the first placed site's coordinates before projection, avoiding
cancellation of small gaps after a large common translation. This cannot recover
separations already lost when input coordinates were rounded to f64.

SpectrumOptions dispatches by dimension:

| Dimension | Method | Output qualification |
| --- | --- | --- |
| 0 | Return F0=0 | Exact zero |
| 1 | Evaluate I([1]) | Exact ranks; f64 lengths |
| 2 | Midpoint grids over [0,pi), returning pi/2 times the finer-grid mean | Grid refinement difference is a diagnostic, not an error bound |
| 3 and above | Gaussian directions; mean of sqrt(pi/2)*I(g) | Seed, samples, sample variance, and standard error are reported |

The Gaussian sampler uses a specified SplitMix64 stream and Box–Muller transform.
The same seed and execution environment reproduce samples. Cross-platform libm
rounding may differ. Uniform samples are strictly between zero and one.
Sample variance uses Welford accumulation and the n-1 denominator; standard error
is sqrt(variance/n). Neither it nor the planar grid difference is a rigorous
bound on numerical error or a guaranteed lower bound.

SpectrumEstimate is a functional estimate, distinct from a graph realization
cost, minimum cost, or a certified numerical lower bound. No claim equates this
functional with all spectral evaluations of arithmetic tensor geometry.

## Resource and numeric limits

SpectrumLimits bounds factors (64 by default), dimension (64), total directions (65536), and
the conservative count directions*(factors-1) of cut evaluations. SpectrumOptions uses 256
coarse planar directions, 4096 Gaussian samples, and seed 0 by default. Planar evaluation
budgets both grids together. The default cut budget is 262144, enough for the default 4096
Gaussian samples with all 64 permitted factors (4096 * 63 = 258048 cuts). These independently
configurable limits can still restrict custom sample counts. Matrix rank limits, by default
1000000 entries and 10000000 work units, are also enforced. Exceeded/overflowed budgets give
SpectrumLimit or RankLimit before sampling. Invalid counts give InvalidIntegrationSettings;
nonfinite directions and numeric overflow are errors.

## Validation

Tests compare GF(2) rank with exhaustive row-span enumeration. Specialized cut
formulas are compared with explicitly expanded graph/CSS amplitudes and exact
integer row elimination, across all cuts of small states. No rounded matrix rank
is treated as evidence of an exact cut rank.

Benchmarks include EPR length, zero-dimensional GHZ3, GHZ3 at 0/1/2, GHZ3 on a unit
equilateral triangle (3/2), GHZ4 on a unit square (2), and the CSS support
`(a,a+b,b,b)` on a unit square in cyclic order (1+sqrt(2)). These are functional
values, not assertions of minimum realization cost.

Tests also cover coincident projections, translation/scaling, a planar embedding
of a line, reproducible Gaussian sampling, statistical diagnostics, invalid
inputs, and resource/numeric failures.

Gaussian validation includes x/y/z axes, diagonals with positive and negative
components, a non-axis-aligned three-point GHZ triangle with half-perimeter value,
a four-point collinear GHZ state, and a product of two EPR pairs with additive
known value. A two-sample check computes the mean, n-1 sample variance, and
standard error directly from their definitions. Sampler checks include known
SplitMix64 words and independent Box-Muller pair and covariance identities.
Translation tests use exactly representable offsets at distance 1e15.

## Graph import without duplicate state definitions

CutState::from_graph and PlacedState::from_graph classify a supported pure Graph
and preserve output order; the placed form uses the original boundary sites and
complete space table. Graph and transport realization cost can therefore share
one source diagram. Inputs and zero states are rejected. No geometry is forgotten.

The recognized family uses Z equality spiders, Identity, Hadamard boxes and
Plain/Hadamard/Transport edges. Equality wires can copy a group variable onto
multiple outputs, covering GHZ/EPR diagrams directly. After equality contraction,
all interacting variables must occur at outputs. Unsupported hidden-variable
interactions and X tensors return InvalidGraphState; arbitrary ZX tensors are
not silently treated as stabilizer states. Decoupled internal equality components
are ignored only after checking their exact rational phase sum is not pi modulo
two. Global nonzero factors and local output-group phases do not affect cut ranks.

For a cut, let C be groups with copies on both sides, A groups wholly left and B
groups wholly right. The exact cut log-rank is `|C|+rank_GF2(adjacency[A,B])`.
Shared copies split the flattening into one block per assignment of C. Within each
block their incident phases are local invertible diagonal factors, leaving the
A/B graph cut rank unchanged. The blocks have identical rank and disjoint row/column
supports. Parallel H interactions cancel modulo two and H self-interactions are
local phases. Integer flattening-rank tests independently cover every small graph,
copy pattern and cut. RankLimits preflight incidence storage and nominal import
work before allocation. General tensor-rank import remains outside this family.

The [Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md) proves the
cut-rank formulas of graph states, of graphs with shared copies, and of CSS states over the
complex numbers. It does not cover the elimination in Rust, the recognition of a graph, or the
integrals.
