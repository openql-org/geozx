<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Audited rewrites

`geozx::rewrite` applies local rules to placed graphs. Every step is atomic, keeps the exact
scalar and the ordered boundary, and is described by a report. For fast simplification of
diagrams on one site, see [whole-diagram simplification](simplify.md).

| API | Result |
| --- | --- |
| `find_matches(&Graph, RuleId)` | All matches in ascending order of identifiers, after validation |
| `check_preconditions(&Graph, &RewriteMatch)` | Whether a match is still valid |
| `apply(&mut Graph, &RewriteMatch, Verification)` | One step and its RewriteReport |
| `simplify(&mut Graph, &[RuleId], limits, Verification)` | A bounded sequence and its SimplifyReport |

## Rules

`RuleId::ZX` contains the first six rules, `GEOMETRIC` the last three, and `ALL` all nine.
Local edges are Plain or Hadamard edges, which join nodes at one site.

| Rule | Pattern | Replacement | Scalar |
| --- | --- | --- | --- |
| ZFusion, XFusion | Two spiders of one color at one site, joined by one Plain edge and no other edge, without self-loops | One spider with the sum of the phases | 1 |
| Identity | An identity node or zero-phase spider with two legs on local edges | One edge, Hadamard if exactly one of the two was | 1, or 2 for a closed Plain loop |
| HH | Two H nodes joined by one Plain edge, with local outer edges | One edge, Hadamard if exactly one outer edge was | 1 |
| Hopf | Two zero-phase spiders of opposite colors at one site, joined by exactly two Plain edges, without self-loops | The two edges are removed | 1/2 |
| Bialgebra | A square of two Z and two X zero-phase spiders with three legs each, joined by four Plain edges | Two spiders joined by a Plain edge | 1/sqrt(2) |
| TransportDirect | An identity node between two Transport edges | One Transport edge | 1 |
| TransportIdentity | A Transport edge between nodes at the same site | A Plain edge | 1 |
| Relocate | A node other than a boundary, without Hadamard edges, whose move to a registered site certainly lowers the cost | The node at the new site | 1 |

The patterns are conservative. For example, spiders joined by several edges are not fused.
[Geometry](geometry.md) and [geometric strategies](geometric-strategies.md) give the
conditions of the last three rules.

In Bialgebra the outer legs of the Z spiders move to the new X spider, and those of the X
spiders to the new Z spider. Outer edges keep their identifiers. For outer Z bits a, b and X
bits c, d, the square is `1/2` if `c = d = a xor b` and zero otherwise. The replacement is
`1/sqrt(2)` under the same condition, which gives the scalar.

Hopf keeps both spiders, even without legs. The factor is the normalization of the two removed
legs of the X spider.

## Matches

A match stores its nodes and all edges at them. If any of these has changed, `apply` returns
StaleRewriteMatch. An incomplete graph fails validation first. Identifiers and matches belong
to the graph in which they were found.

## Verification

- `Verification::default()` is `Exact` with the default EvaluationLimits. It compares the
  complete matrices before and after each step, including implicit scalars such as spiders
  without legs.
- `Exact(limits)` chooses other limits.
- `NotRequested` skips this comparison, and the report says so. Structure, phase addition,
  boundaries, scalars, and transport costs are still checked.

An unsupported phase, an exceeded evaluation limit, or an overflow is an error, not a change
to unverified rewriting.

## Reports

`RewriteReport` lists the rule, the involved nodes and edges, removed nodes and edges, added
edges, and the coefficient and factor before and after. No rule changes the boundary or its
sites, which every step checks. The size of a report depends on the matched place, not on the
diagram.
`involved_edges` includes edges that a fusion reconnects. `numerical_tolerance` is always None,
since no rule uses a tolerance.

`cost` lists the symbolic transport terms `||p - q||` that the step `removed` and `added`, and
the relation that was checked:

| CostRelation | Rules |
| --- | --- |
| UnchangedTerms | The six local rules |
| TriangleInequality { via } | TransportDirect |
| ZeroLengthRemoval | TransportIdentity |
| IntervalBound | Relocate, with a lower bound of the removed and an upper bound of the added terms as binary64 bit patterns |

## Sequences

`simplify` applies the first match of the first rule in the given list that has one, until it
stops. It examines again only the places near the last change.

| StopReason | Meaning |
| --- | --- |
| NoMatch | No rule in the list matches. An empty list gives this result |
| StepLimit | `max_steps` steps were made, and another match exists |
| WorkLimit | `max_work` was exhausted |

`limits` is a `RewriteLimits`, with 100000 steps and 100000000 work units by default, or a
plain number of steps. Work counts the incidences visited by matching and by the steps, which also
bounds the size of all reports.
Evaluation has its own limits. A step or work limit is a normal end: the steps made so far are
kept. An error undoes the complete call, including earlier steps.

NoMatch is not a normal form, and the result is not a smallest diagram.

## Other rules

- `rewrite::extension` accepts [user-defined rules](geometric-strategies.md) without a change
  of `RuleId`.
- `rewrite::axiom` contains published complete sets of [axioms](zx-axioms.md). `simplify` does
  not use them.

## Validation

Every local rule is compared with exact matrices for Clifford+T phases and all combinations of
outer edge kinds. Tests also cover closed components, rejected shapes, stale matches, atomic
failure, and exact limits. Two equal CNOT gates reduce to two wires with scalar one. The
[Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md) proves the
tensor identities of the six local rules.

```sh
cargo run --example local_rewrite
```
