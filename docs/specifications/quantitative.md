<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Quantitative comparison and directed rewriting

This contract defines the local quantitative model. It does not claim a general formalization
of quantitative monoidal algebra or an equivalence with arithmetic tensor geometry.

## Separate relations

| API in geozx::quantitative | Meaning |
| --- | --- |
| semantic_equal(before, after, limits) | Exact tensor equality or difference, or Unknown when evaluation is unavailable |
| compare_costs(before, after, policy) | Numerical realization-cost comparison, independent of semantic equality |
| compare(before, after, limits, policy) | Same-interface semantic relation, numerical costs, and directed distance classification |
| apply_nonincreasing(graph, candidate, limits, policy) | Atomic exact-semantic rewrite with a local nonincrease certificate and numerical audit |
| simplify_nonincreasing(graph, rules, cap, limits, policy) | Bounded deterministic sequence of certified steps, atomic as a whole |

Semantic comparison requires the same space dimension and ordered boundary site
IDs and coordinates. Boundary node IDs need not match. Invalid graphs or interface
mismatches are errors. Equal coordinates at distinct site IDs remain distinct.

UnsupportedPhase, EvaluationLimit, and ArithmeticOverflow during evaluation produce
SemanticRelation::Unknown. They do not establish inequality. The supplied evaluation
budget applies separately to each operand. Structural failures still propagate as
errors, even if another operand's evaluation is unavailable.

## Directed distance

For equal tensor semantics and ideal real realization costs, the chosen model is

```text
d(before,after) = max(C(after)-C(before), 0).
```

Different exact tensors at the same interface give Infinite. Unavailable tensor
comparison gives Unknown(error). A FiniteEstimate records the f64 approximation;
it has no certified numerical error bound. Zero estimated distance does not prove
rewrite reachability, graph equality, or minimal realization cost.

NumericalPolicy has finite, nonnegative absolute and relative tolerances.
The cost-ordering threshold is
`absolute + relative * max(C(before), C(after))`.
CostComparison records this threshold, the selected policy, and the signed delta.
Ordering is EstimatedDecrease, WithinTolerance, or EstimatedIncrease.
WithinTolerance never asserts exact equality and never clips a positive distance.
Overflow in the threshold or geometric cost is a typed GeometryOverflow error.

Directed rewrite reports retain both the numerical comparison and the symbolic CostRelation
certificate. Certificate validity does not depend on the numerical ordering. The adopted
certificates are unchanged transport terms, triangle inequality at an explicit intermediate
site, removal of a same-site zero term, and disjoint outward-rounded cost intervals of the
changed terms for [relocation](geometric-strategies.md). Exact tensor verification remains
mandatory in these APIs. A stale candidate, unsupported evaluation, arithmetic failure, or
unavailable numerical report leaves the source unchanged.

## Position-aware graph composition

Graph::tensor(rhs) puts self's ordered input/output lists first.
Graph::compose(rhs) means self after rhs. Both require equal complete site tables;
compose also requires matching interface lengths and ordered site IDs.
Incompatible spaces give SpaceMismatch; incompatible sequential interfaces give
BoundaryTypeMismatch.

The right operand's graph IDs are freshly allocated; the left operand's graph IDs
remain. Geometry is not shifted or merged. Scalars multiply exactly, and each
original edge remains represented. Sequentially glued boundaries become Identity
nodes connected by Plain edges. These local insertions preserve the original
transport terms, so no implicit cost reduction occurs. Run rewrites explicitly
when simplification is desired. Inputs are never mutated, including on overflow.

## Ideal-model checks

The following reasoning concerns exact real costs, exact semantics, and compatible
interfaces; it is not a guarantee about rounded f64 comparisons.

- Reflexivity follows from tensor equality and a zero cost difference.
- For finite distances, semantic equality is transitive, and
  `[z-x]+ <= [y-x]+ + [z-y]+` gives the directed triangle inequality. If either
  right-hand distance is infinite, the bound is immediate. Two finite right-hand
  distances cannot have semantically different outer endpoints.
- Unsimplified sequential and parallel composition retain all transport terms,
  so their ideal costs add. Tensor contraction preserves equal algebraic maps.
  Adding a common compatible context preserves finite cost differences.
- More generally, positive-part subadditivity bounds the distance of sequential or
  parallel composites by the sum of the component distances. This only uses exact
  semantic equality and additive realization cost when the right side is finite.
- A zero context may turn unequal tensors into equal ones; equality of contextual
  distance with the original distance is therefore not asserted for infinite cases.

Tests check explicit triangle examples, common sequential/parallel contexts,
additive costs, matrix composition and Kronecker agreement, cup/cap scalars,
associativity/interchange examples, error classifications, and transactional traces.
These examples do not establish completeness, arbitrary quantitative inference,
or preservation of a full position-aware axiom system of quantitative monoidal algebra.

The [Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md) proves, for
exact real costs, that costs add under composition. For the directed distance it proves
reflexivity, the triangle inequality, and the bound for composites. It does not cover f64
estimates or tolerances.

```sh
cargo run --example quantitative_comparison
```
