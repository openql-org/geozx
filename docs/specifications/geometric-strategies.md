<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Geometry-preserving interfaces and extensible strategies

## Relocating an internal tensor

RuleId::Relocate considers existing registered sites for nonboundary nodes whose
incidences are Plain or Transport. It keeps the tensor kind, phase, scalar, all
ordered boundaries and site identities. Moving the node replaces each identity
connection by Plain when its ends share a site, or Transport otherwise. It does
not delete an intervening operation. Hadamard incidences are excluded because
replacing a normalized H by transport would change the map.

The rule retains only strict decreases certified by disjoint Euclidean cost intervals. Only the
terms at the moved node change, so the bounds cover these terms: the lower bound of the old
terms must exceed the upper bound of the new terms. The complete cost then decreases by the
same amount, however large the other terms are. Every subtraction, square, positive sum and
square root is rounded outward using next_down/next_up; lower bounds are clamped to zero. This
uses the usual binary64 arithmetic model and Rust's specified [rounded square
root](https://doc.rust-lang.org/std/primitive.f64.html#method.sqrt), not the unspecified
precision of hypot/powf/powi. Inputs denote the exact stored binary64 coordinates, not unknown
pre-rounding real coordinates. Very large squares may make certification unavailable even when
hypot can estimate a norm. Such a candidate is skipped; overlapping intervals never authorize a
move.

The commit audit independently recomputes the recorded interval endpoints from the symbolic
transport terms that differ between the two graphs. IntervalBound stores their binary64 bit
patterns; forged endpoints, NaNs, negative bounds and nonstrict decreases are rejected. No
NumericalPolicy tolerance decides applicability. The
[Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md) proves that
outward-rounded operations enclose a distance and that disjoint intervals of the changed terms
give a strict decrease of the complete cost. It assumes, and does not prove, that next_down
and next_up round binary64 operations outward. The certificate does not prove global geometric
optimality. The finite existing-site search cannot discover a new Steiner point not present in
the space. Search and exact verification can be expensive on large graphs.

An equilateral GHZ star moves from a corner (cost 2) to a registered centroid
(cost sqrt(3)). A T spider between two returning transports moves home while
retaining its phase, reducing cost from 2 to 0. RuleId::GEOMETRIC and ALL include
this rule after direct transport and zero-length transport cleanup.

## Explicit hub realization for ordinary ZX algorithms

`geometric::normalize_at(graph, hub, limits, verification)` explicitly chooses a
new implementation at a registered hub. LocatedGraphLike retains the original
space and ordered input/output sites. Its logical() accessor exposes an ordinary
R^0 graph-like view for mathematical algorithms. Its to_graph() embeds the
computation at the hub and restores every boundary site through explicit transport.

The operation deliberately changes internal realization geometry: its cost may
increase. It is neither an implicit geometry quotient nor a nonincrease rule.
The source is immutable. Default exact verification compares the complete original
and realized maps; NotRequested remains explicit. The ordinary normalize API
keeps rejecting multisite graphs, preventing accidental loss of geometry.

The wrapper supports bounded Clifford reduction, XY/Pauli flow, and extraction.
LocatedCircuit separates its logical circuit from its physical to_graph() result.
Exact normalization factors and phase conventions are retained. Flow certificates
are statements about the logical open graph; they do not certify routing costs.
Extraction still requires a square interface and may stall on unsupported graphs.
A hub strategy does not make rectangular state preparation a unitary gate list.

## Compatible site registries

EuclideanSpace::merged unions registries only when dimensions agree and every
shared SiteId has identical coordinates. Different IDs remain different even at
coincident coordinates; conflicting coordinates give SpaceMismatch. This is a
compatibility check on identities, not an inference from coordinate equality.
Graph::compose_compatible and tensor_compatible explicitly use this union before
ordinary composition. All sites, including unused sites, are retained, and source
graphs remain unchanged. Strict compose/tensor retain their existing full-registry
contract. Boundary compatibility and scalar arithmetic are still checked.

## User-defined metrics and rules

geometry::TransportMetric and wire_cost_with allow caller-defined transport
lengths over the site registry. Every returned length must be finite and nonnegative;
otherwise GeometryOverflow is returned. Parallel transports are counted separately
with compensated summation. The metric can use coordinates or an external site-ID
model. EuclideanSpace remains the concrete coordinate carrier; abstract space types
and generic non-Euclidean spectrum integration are not implemented.

The built-in relocation certificate is specifically Euclidean. A custom metric
estimate is not automatically a certificate for that metric's nonincrease.

rewrite::extension::CustomRule proposes a new Graph or no proposal. apply_custom
and simplify_custom own the transaction: validate the source/proposal, preserve
the full space and ordered boundary IDs/sites, check requested exact tensor
semantics, then commit. Errors leave the source unchanged; bounded sequences roll
back completely on error. Unchanged proposals are ignored. A step cap distinguishes
remaining proposals from exhaustion, but custom strategies need not terminate
without it. Explicit NotRequested trusts the supplied mathematical rule and is
reported as unverified. There is no implicit cost-nonincreasing claim.

Custom implementations are ordinary trusted Rust code: their internal CPU work,
allocation and external side effects cannot be bounded or rolled back by the
mathematical core. They must supply their own search budgets. No plugin code is
loaded or executed from input circuit files. New rules do not require adding a
RuleId variant. Public checked set_phase, add/remove and relocation operations
support proposals; the commit boundary still enforces the contract above.

```sh
cargo run --example geometry_pipeline
```
