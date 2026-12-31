<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Graph-like normalization and Clifford elimination

## Scope and interfaces

`graphlike::normalize(graph, limits, verification)` returns a new `GraphLike`.
The input is validated and never modified. Nodes must share a single site, and
Transport edges are rejected with ExpectedOrdinaryZx. The complete site table
is preserved, including unused sites. Geometric graphs can be deliberately
mapped with `forget_geometry()` first; normalization never performs that quotient
implicitly. This is an ordinary ZX optimization component within the geometric
library, not a routing optimizer.

`GraphLike::new(graph)` checks an already normalized graph. Every nonboundary
node must be a Z-spider, all internal edges must be Hadamard, and the internal
graph must be simple and loop free. Each boundary connects through a Plain edge
to a distinct spider, including across the two ordered boundary lists. Empty
and scalar diagrams are allowed. Violations return NotGraphLike. The wrapper
exposes immutable `graph()` access and ownership transfer through `into_graph()`.

## Normalization

The deterministic process performs the following exact transformations:

- Change X to Z by toggling Plain/Hadamard on every incidence. A self-loop has two
  incidences and is therefore toggled twice. This is normalized H on every leg.
- Express Identity as a zero-phase Z-spider and Hadamard as such a spider with
  one incident H toggled.
- Fuse Plain-connected Z-spiders by adding phases. Plain self-loops contribute
  no factor. A Hadamard self-loop adds pi phase and scalar `1/sqrt(2)`.
- Cancel a pair of parallel Hadamard edges with scalar `1/2`, retaining an odd
  edge if present.
- Insert zero-phase spiders to provide distinct Plain boundary attachments.
  A pair of H edges with a degree-two zero-phase spider expresses identity.

Ordered boundary IDs and sites are unchanged; internal IDs may disappear and
new IDs may be allocated. Removed node layouts are not synthesized onto another
node. General rational phases remain symbolic, subject to checked arithmetic.

GraphLikeLimits defaults to 256 vertices, 4096 edges, and 10000 elementary
normalization steps. Size is checked initially, after every step, and at the
end. Exceeded limits return GraphLikeLimit rather than a partially normalized
result. These are structural budgets, not a wall-clock bound.

## Local complementation

`local_complement(v, verification)` requires an internal spider of phase
`s*pi/2`, with `s = +1` or `-1`, without boundary neighbors. It removes v,
complements the simple graph on its neighbors, and subtracts `s*pi/2` from every
neighbor phase. With normalized H edges, it multiplies the scalar by

```text
(1 + i^s) * sqrt(2)^(E_after - E_before).
```

To check the phase and scalar convention, fix neighbor bits x_j and expand the
sum over the removed bit. For integer k = sum_j x_j,

```text
1 + i^s*(-1)^k
  = (1+i^s) * exp(-i*s*pi*k/2) * (-1)^(sum_{j<l} x_j*x_l).
```

The edge-count correction accounts for every normalized H factor, including
preexisting neighbor edges that are removed by complementation.

## Pivot elimination

`pivot(u,v, verification)` requires an adjacent pair of internal spiders with
phases `a*pi` and `b*pi`, a,b in {0,1}, neither adjacent to a boundary. Let A and
B be their neighbor sets with u and v excluded. Remove both spiders; for each
ordered pair (i,j) in A x B, toggle edge i-j when i != j and add pi phase when
i == j. Add b*pi to A and a*pi to B. A pair of shared neighbors toggles twice;
it is not toggled once by accident. The scalar multiplier is

```text
2 * (-1)^(a*b) * sqrt(2)^(E_after - E_before).
```

Indeed, with parity sums p and q over A and B, the removed variables give
`sum_{u,v} (-1)^(uv + u*(p+a) + v*(q+b)) = 2*(-1)^((p+a)*(q+b))`.
Expanding that product gives the edge toggles and linear phases above.

## Verification and bounded reduction

Both operations work on a clone, validate the resulting graph-like form, and
commit only after the selected Verification succeeds. Invalid targets return
InvalidGraphRewrite; unknown node IDs, phase/coefficient overflow, and exact
evaluation errors propagate without modifying the source. Reports identify
removed nodes, coefficient and deferred-factor values before and after, and
semantic verification status.

`Verification::default()` requests exact matrix equality under the normal
EvaluationLimits. Explicit NotRequested records that matrix equality was not
checked. It does not disable structural preconditions or checked scalars.
Normalization verifies the whole transformation; individual elimination methods
verify each elimination.

`reduce(max_steps, verification)` repeatedly chooses an internal half-pi spider,
then an eligible adjacent Pauli pair, in ID order. It returns a
GraphLikeReductionReport with `steps` and `stop` (the shared `rewrite::StopReason`).
NoMatch means no supported
internal elimination remains; StepLimit means an applicable elimination remains
but the cap prevents it. This includes a zero cap, and a cap reached exactly
when the last match disappears gives NoMatch. It commits the bounded prefix and
rolls back the entire sequence on an error. Each operation removes vertices,
so it cannot cycle. NoMatch is not a completeness or minimum-size certificate.

Boundary elimination, phase-gadget fusion, and the reduction of T counts are outside this
procedure. [Whole-diagram simplification](simplify.md) includes them without keeping
identifiers, and the [graph gadget pass](graph-gadgets.md) fuses gadgets with equal support
and keeps identifiers.

The graph-theoretic approach is described in Duncan, Kissinger, Perdrix and van
de Wetering, [Graph-theoretic Simplification of Quantum Circuits with the
ZX-calculus](https://arxiv.org/abs/1902.03178). The scalar identities above follow
from this library's normalized-H tensor definitions; no external implementation
is used.

Normalization powers and Clifford root phases are retained as GlobalFactor values
when coefficient expansion would overflow. Local complementation encodes
`1+i^s` as sqrt(2)*exp(i*s*pi/4), and pivot encodes its signed 2 similarly.
Graph scalar/factor metadata must be consumed together. A representable structural
rewrite does not fail merely because an intermediate sqrt(2) power is too large.
Phase arithmetic and genuinely unrepresentable evaluated coefficients still fail.
For multisite inputs use the explicit [hub strategy](geometric-strategies.md).

The [Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md) proves
local complementation and pivot for complete diagrams with these scalars, and the color
change, parallel edges, and self-loops of the normalization. It does not prove that the Rust
code builds the modeled graphs, nor the order and termination of `reduce`.
