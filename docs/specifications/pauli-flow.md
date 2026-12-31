<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Pauli flow on labelled open graphs

`pauli_flow::find_pauli_flow(graph, labels, limits)` searches a GraphLike open
graph with explicit XY, XZ, YZ, X, Y, or Z measurements. Enum variants are Xy,
Xz, Yz, X, Y, Z. Labels must cover exactly the nonoutput spiders; measured input
labels are restricted to Xy, X, or Y. Invalid labels return InvalidMeasurementLabels.
Explicit labels describe an associated MBQC open graph. They do not reinterpret
ZX spider tensors as another measurement plane or certify the graph's current
linear map. Boundary vertices are not measurement vertices. Existing GraphLike conditions,
including its single site and distinct boundary attachments, remain required.

The definition is Pauli flow, conditions P1-P9 of Definition 2.4 in
[Mitosek and Backens, An algebraic interpretation of Pauli flow](https://arxiv.org/html/2410.23439v1).
Let x(v) indicate membership in a correction set c(u), and z(v) membership in its odd
neighborhood. The local conditions at u are:

| Label at u | Required (x(u), z(u)) |
| --- | --- |
| XY | (0,1) |
| XZ | (1,1) |
| YZ | (1,0) |
| X | z(u)=1 |
| Y | x(u) XOR z(u)=1 |
| Z | x(u)=1 |

For another nonfuture vertex v, the induced correction must commute with its
measurement: XY/XZ/YZ allow only I, X allows I/X, Y allows I/Y, Z allows I/Z.
Every correction set excludes inputs. Outputs are future vertices.

Certificates contain output-first layers and a correction set per nonoutput.
Layer zero is exactly the outputs; all vertices occur once, and later numbered
layers are earlier measurements. Other layers are nonempty. Empty graphs use
one empty output layer. Empty input or output interfaces are supported. Pauli
corrections can involve their own vertex and nonfuture Pauli-measured vertices;
focused XY-gflow restrictions must not be imposed on them.

## Search and independent checking

The implementation is independent and std-only. It repeatedly solves GF(2)
constraints for each unprocessed target. Unknowns are membership bits on all
noninputs, including nonfuture Pauli vertices. The target's local requirements
and the commutation conditions on other remaining vertices form an augmented
linear system. Free variables are set to zero. Solvable targets form a new
backward layer; partial order constraints never tighten when vertices are removed.

This search is complete for the specified conditions within its budgets: in any
valid ordering, a latest remaining vertex satisfies precisely these constraints.
Thus a nonempty remaining set with no solution cannot have Pauli flow. Choosing
a solvable layer cannot invalidate another vertex's future feasibility, since
it only removes constraints. Search is a bounded polynomial method with an
O(n^5) dense-elimination upper bound, not the faster cubic algorithm from the paper.
It does not promise focused corrections or minimum measurement depth.

Found contains a checked certificate. NoFlow contains the blocked spider IDs.
NoFlow concerns the labelled graph only; it does not prove nonunitarity or
failure of other extraction methods. Search does not rewrite the graph.

`validate_pauli_flow` computes neighborhood parities and checks local, order,
input-exclusion, and domain conditions directly. It does not call the solver or
reuse its equation construction. Invalid certificates return InvalidPauliFlow.
The finder invokes this validator with a separate budget before returning Found.

`xy_measurements` explicitly classifies integer XY phases as X, odd half-integer
phases as Y, and other rational phases as XY. It does not infer XZ, YZ or Z, alter
stored phases, or implement measurement channels. `Measurement::from_xy_phase`
exposes the same single-angle classification.

PauliFlowLimits defaults to 128 spiders and 100000000 work units. Adjacency and
augmented-system allocations, elimination, and parity checking are budgeted.
Budget failure is PauliFlowLimit, never NoFlow. A larger vertex cap does not
implicitly enlarge the work budget. Invalid inputs and all failures leave the
source graph unchanged.

## Acceptance and boundaries

Tests compare search with independent permutations of measurement order and
exhaustive correction subsets for small labelled graphs, and compare validation
with Pauli-commutation truth tables over local and same/earlier-layer corrections.
They also check the all-XY correspondence to focused gflow, a Pauli-only case
without XY gflow, malformed labels/certificates, and resource boundaries.

These certificates are structural. The separate
[measurement-pattern extractor](measurement-pattern.md) consumes inferred XY/X/Y
labels to construct exact selected and corrected branches. General explicit
XZ/YZ/Z labels do not yet have a corresponding ZX measurement representation.
`extract_certified` continues to require its existing focused XY-gflow certificate.

The [Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md) proves for
the labels XY, X, and Y that a flow with these conditions makes every corrected branch equal
to the source tensor. It covers neither the labels XZ, YZ, and Z nor the search and its
completeness.

```sh
cargo run --example pauli_flow
```
