<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Geometry API

This contract defines sites, transport costs, and the zero-dimensional reduction.

| API | Contract |
| --- | --- |
| EuclideanSpace::distance(a,b) | f64 Euclidean distance; unknown sites and range failures return typed errors |
| wire_cost(&Graph) | WireCost { value, transport_count }; sum of transport lengths, not a minimum |
| Graph::forget_geometry() | Explicitly maps every site to the standard site and Transport edges to Plain |
| Graph::embed_at(space,site) | Places ordinary R^0 ZX syntax at one selected site |
| EuclideanSpace/Graph::isometric_embed(n) | Appends zero coordinates; rejects n below the original dimension |

APIs accepting graphs validate them first. Transformations return new graphs and
leave the original unchanged. Phases and scalars remain exact; distances and their
sum are `f64` approximations. `WireCost` carries no rigorous numerical error bound
or optimality guarantee.

`rewrite::RuleId::TransportDirect` and `TransportIdentity` use audited
`apply`/`simplify`. Their `CostAudit.relation` is `TriangleInequality { via }` and
`ZeroLengthRemoval`. `Relocate` uses an `IntervalBound`; see
[geometric strategies](geometric-strategies.md). Local ZX rules have `UnchangedTerms`.
`cost.removed` and `cost.added` are the symbolic qubit transport terms that changed; obtain
numerical estimates of complete graphs separately with `wire_cost`.

Geometric proof conditions are distinct from rounded numerical comparisons.
Rules do not use numerical tolerances to establish applicability.

Equal coordinates do not authorize removal of transport between different site
IDs. Explicitly use the quotient map `forget_geometry()` to erase that distinction.
For ordinary ZX graphs, `U(J(D)) = D` is tested as syntactic equality, including IDs,
counters, layout, and scalars. U discards geometry and is not generally invertible.

Tests cover dimensions 0–3, negative coordinates, distance symmetry and scaling,
large-coordinate and sum overflow, parallel transport, exact semantics of direct
transport, equal-length cases, local transport, rejection of intervening operations,
coincident distinct sites, self-loops, forgetting/embeddings, layout independence,
and rejection of uncertified cost changes.

```sh
cargo test --test geometry
cargo run --example geometry_transport
```

Graph::compose and Graph::tensor combine graphs with the same complete site table.
Both retain transport terms and ideal additive realization costs; see the
[composition contract](quantitative.md#position-aware-graph-composition).

The [geometric strategy and extension contract](geometric-strategies.md) covers
certified internal relocation, explicit hub realizations, compatible-registry
composition, custom transport metrics and external rewrite proposals.
