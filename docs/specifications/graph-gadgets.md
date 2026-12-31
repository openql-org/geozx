<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Equal-support graph phase-gadget fusion

`graph_gadget::fuse_phase_gadgets(&GraphLike, GraphGadgetOptions)` returns a new
graph-like diagram and a bounded fusion trace. It reads graph structure directly,
without circuit provenance or an external ZX engine. This transformation is
separate from gate-level parity-block resynthesis and internal Clifford reduction.

## Recognized form

A gadget consists of a zero-phase internal Z spider (the axel), one adjacent
nonzero-phase Z leaf, and a nonempty support of other neighboring Z spiders.
The leaf has internal degree one. Neither leaf nor axel is attached to an input
or output boundary. The support is the exact set of neighbor NodeIds with the
leaf excluded; equal degrees or equal coordinates do not imply equal support.

GraphLike already requires normalized Hadamard internal edges, no loops or
parallel internal edges, and distinct Plain boundary attachments. Support spiders
may have arbitrary other incidences, phases, or boundaries. Their tensors are not
modified. Recognized gadgets with identical support have distinct axels and leaves:
a common axel would give different support sets when different leaves are excluded;
a leaf of degree one cannot belong to two axels. Equal support also excludes either
axel/leaf from the other gadget's support. The removed pairs are therefore disjoint
from each other and from their common support.

Initially zero-phase leaves, empty support, boundary-attached axels/leaves and
nonzero-phase axels are outside this recognizer. They remain unchanged unless
another supported fusion applies elsewhere. There is no implicit pivot, local
complementation, phase teleportation or TODD pass. NoMatch denotes exhaustion
of this pattern alone, not a complete or optimal ZX normal form.

## Exact tensor identity and normalization

Fix the bits x on a support S of size k. Summing the axel bit a and leaf bit l,
using normalized H entries `H[a,b]=(-1)^(a*b)/sqrt(2)`, gives

```text
sum_{a,l} sqrt(2)^[-(k+1)] * (-1)^[a*(l + sum_j x_j)] * exp(i*pi*alpha*l)
  = sqrt(2)^(1-k) * exp(i*pi*alpha*parity_S(x)).
```

Indeed, the sum over a is two when `l=parity_S(x)` and zero otherwise. Multiplying
two such gadget factors adds alpha and beta modulo two. If the sum is nonzero,
one axel/leaf pair is removed, the retained leaf receives the sum, and the graph
scalar is multiplied by `sqrt(2)^(1-k)`. If the sum is zero, both pairs are removed
and the scalar is multiplied by `sqrt(2)^[2*(1-k)]`. These factors account for
every normalized H edge; no global phase or normalization is discarded.

The identity holds pointwise in the support bits, so arbitrary surrounding tensors
and entangled interfaces are permitted. General rational phases can be fused
symbolically with checked RationalPhase arithmetic. The multiplier is applied to the
[deferred factor](semantics.md#deferred-graph-normalization) of the graph, so a large power
of sqrt(2) alone does not overflow. A phase sum outside the finite rational range returns
ArithmeticOverflow.

## Ordering, trace and atomic behavior

Candidates are scanned in leaf NodeId order. For each exact support, its first
candidate is retained and the next matching candidate is fused with it. After each
fusion the structural view is rebuilt, so no stale candidate is applied. A normal
fusion removes two vertices and a zero-sum fusion removes four; the process cannot
cycle. It need not find every cost-saving sequence of other graph transformations.

The result has graph, steps, stop, work_consumed and semantics. Each step records support,
removed IDs, retained_leaf (None for zero-sum removal), both source phases, their sum, and the
scalar coefficient and factor before/after. Boundary order, surviving node IDs and layouts,
site identity and the complete space table (including unused sites) are preserved. Geometry is
never forgotten implicitly.

NoMatch means no recognized pair remains. StepLimit means an applicable pair
remains but max_steps prevents another fusion, including a zero cap. Finishing the
last pair exactly at the cap gives NoMatch. A successful report may return a bounded
prefix; any error returns no partial result and leaves the source unchanged.

## Resource limits and verification

Defaults are 256 total vertices, 4096 edges, 10000 fusions and 10000000 work units.
Vertex and edge limits include boundaries and are checked before copying. All
limits are inclusive. Exhaustion returns GraphLikeLimit; underlying arithmetic,
validation and evaluation errors propagate.

The shared bounded OpenGraph view supplies indices, dense adjacency and ordered
boundary attachments. Per search, it charges N^2+V+E for N spiders, V total vertices
and E edges. This feature adds N^2 for degree scans and 2*N for each examined
nonzero, unattached degree-one leaf (including rejected axels). Initial copying
charges V+E. A merge charges V+5*E+2*|S| for copying, removals, validation and
support processing. These are deterministic algorithm-specific work units, not
wall-clock bounds or allocation-failure recovery. Dense structural storage is
O(N^2); repeated searches/copies are deliberately bounded rather than advertised
as linear-time graph optimization. Grouping uses exact ordered NodeId vectors.

Default verification compares the complete source/result matrices, including
scalar. An unchanged result establishes equality by identity without evaluation,
even for symbolic phases or a zero step cap. Explicit NotRequested skips matrix
comparison while retaining structural checks and exact arithmetic; the report
records NotRequested. UnsupportedPhase, EvaluationLimit and finite coefficient
overflow never trigger an automatic numerical or unverified fallback.

## Validation

Tests independently sum the local parity tensor identity for support sizes one
through three, every simple support-neighborhood graph and nonzero Clifford+T
phase pair. They compare both source and fused matrices to this definition,
including complex nonunit scalars, cancellation and normalized-edge factors.
Other tests cover differing supports, shared-axel near misses, boundary guards,
excluded forms, repeated fusion, exact stop reasons, inclusive work/size limits,
symbolic phases, early/late overflow, zero scalars, sparse IDs, rectangular ordered
interfaces, geometric embeddings and unused sites.

The [Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md) proves one
fusion, with a nonzero or zero phase sum, as an equality of complete tensors including the
scalar. It does not prove the recognizer, repeated fusion, or limits.

```sh
cargo run --example fuse_graph_gadgets
```
