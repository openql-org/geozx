<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Exact reference semantics

This contract defines the reference tensor semantics and exact coefficients.
It does not claim mathematical completeness.

## Coefficients

`Cyclotomic8` represents `(a0+a1ω+a2ω²+a3ω³)/2^b`, with `ω⁴ = -1`,
coefficients `[i128; 4]`, and exponent `b: u32`. Common factors of two are removed;
zero has exponent zero.

Addition, subtraction, multiplication, and conjugation are exact within the finite
representation. Intermediate products, sums, or denominator alignment outside
this range return `ArithmeticOverflow`, even when a final result might fit.
Arbitrary-precision arithmetic is not provided.

A `RationalPhase` can be evaluated only when its reduced denominator divides four;
other phases return `UnsupportedPhase`. A graph's explicit multiplicative scalar
starts at one. Failed scalar multiplication leaves the graph unchanged.

## Tensors

A Z-spider entry is one when all leg bits are zero, `exp(iπα)` when all are one,
and zero otherwise. With no legs, it is `1 + exp(iπα)`.
An X-spider applies normalized H to every leg and evaluates as
`2^(-degree/2) * (1 + (-1)^parity exp(iπα))`.

H has entries `(-1)^(a*b)/sqrt(2)`; identity is the Kronecker delta.
Cup and cap are unnormalized two-legged zero-phase Z-spiders.
After forgetting position, transport is an identity contraction. Its geometric
cost is a separate evaluation.

Matrices are row-major, with output bits as rows and input bits as columns.
The first boundary in each ordered list is the most significant bit.
A graph with no inputs or outputs gives a one-entry scalar matrix.
Each self-loop endpoint and each parallel edge retains its own leg.

The default `evaluate` contracts exact factors by variable elimination. Plain and
Transport edges and Z-spider legs identify binary variables. X-spiders contribute
parity factors; Hadamard nodes and edges contribute normalized H factors. Boundary
bits are fixed and internal variables are summed, including the explicit scalar.
A deterministic smallest-neighborhood ordering reduces intermediate factor size.
`evaluate_reference` independently enumerates all edge-end assignments and is
retained for small-graph cross-checks.
Unsupported phases are checked on all nodes before any zero-value short circuit.

`Matrix::compose` means `self ∘ rhs`. `tensor` is the Kronecker product with self's
boundary bits first. These operations compose algebraic maps. The library also provides
position-aware Graph composition with explicit shared-site-table checks; see
[the quantitative contract](quantitative.md). Graphs can also be wired explicitly.

## Limits

Both evaluators are exact and resource bounded. Contraction remains exponential
in the width of intermediate factors.
Default `EvaluationLimits` are:

- At most 128 edges.
- At most 4096 matrix or intermediate factor entries.
- At most 2,000,000 work units.

The default evaluator charges factor construction and elimination across all
matrix entries against the work budget. Planning is not a CPU-time guarantee.
An intermediate factor can exceed the entry limit even for a small output matrix.

The reference evaluator estimates `2^(2*edges) * matrix_entries * (nodes + 3*edges + 1)`
using checked arithmetic before enumeration or matrix allocation. Exceeding a
limit returns `EvaluationLimit`. A graph may satisfy the edge limit and still
exceed the work budget.

Matrix composition budgets `result_entries * inner_dimension`; tensor products
budget their result entry count. Work units bound algorithm-specific effort, not CPU time.
No implicit floating-point fallback, projective comparison, or approximate rank
calculation is provided.

## Adjoint

`RationalPhase::negated()` returns the canonical additive inverse modulo two,
including phases outside Clifford+T. It is exact and involutive.

`Graph::adjoint()` validates the source, conjugates its explicit scalar, negates
all spider phases, and exchanges the ordered input and output lists without
reversing either list. Nodes, edges, IDs, incidence order, allocation counters,
sites, coordinates, and layout are preserved. Plain, Hadamard, and Transport
edges are real symmetric tensors and retain their kinds. The operation returns
a new graph, leaving the source unchanged on success or failure. Scalar
conjugation can return `ArithmeticOverflow`.

`Matrix::adjoint(limits)` is the exact conjugate transpose and exchanges the
input/output qubit counts. It checks entry and work budgets before allocating;
work is charged once per coefficient. Coefficient conjugation is checked.

Whenever evaluation is available, `evaluate(g.adjoint()) = evaluate(g).adjoint()`.
Adjoint reverses sequential composition and preserves tensor-product order:
`(a compose b)† = b† compose a†` and `(a tensor b)† = a† tensor b†`.
An adjoint is an inverse only for unitary maps. Transport cost is unchanged;
this operation does not establish minimum cost or eliminate transport edges.

## Deferred graph normalization

The full graph multiplier is `graph.scalar() * graph.factor()`. scalar() is the
Cyclotomic8 coefficient part; factor() is a GlobalFactor storing a signed sqrt(2)
power and rational pi phase. multiply_factor compacts the coefficient when it
fits and otherwise retains the multiplier exactly. Always consume both parts.
Scalar metadata is copied/conjugated/composed with the graph, including geometry
transformations. When a coefficient product, including one arising in graph or
Program composition, does not fit, multiply_scalar moves the operands' common powers
of sqrt(2) into factor(). A product whose remaining coefficients do not fit is
ArithmeticOverflow and leaves the operands unchanged.

Evaluators validate global phases even for zero entries and apply the deferred
factor after contraction/enumeration. Dyadic denominator cancellation occurs before
factor expansion, avoiding overflow from normalization powers alone when the final
coefficient fits. Cyclotomic8 multiplication also cancels available denominator
powers before coefficient products. Finite coefficient, phase, exponent and work
limits still apply; this is not arbitrary-precision arithmetic. Approximate complex
evaluation retains its own overflow/precision limitations.

Diagram::to_factored_graph retains its stored multiplier directly in Graph.
Diagram::to_graph remains the explicit bounded Cyclotomic8 expansion path and can
fail for a large power or non-Clifford global phase. Use the factored path for
large structural normalization/reduction/extraction pipelines. Exact evaluation
still rejects phases outside its coefficient domain; no numerical fallback occurs.
