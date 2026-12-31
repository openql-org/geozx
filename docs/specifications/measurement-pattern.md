<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Pauli-flow measurement-pattern extraction

`measurement_pattern::extract_measurement_pattern(graph, options)` extracts an
immutable, flow-certified resource circuit and measurement schedule from a
GraphLike. It supports rectangular interfaces, ordered boundaries, source scalars,
and the XY semantics of ordinary Z-spider phases, including their X/Y special
cases. It does not assume a circuit construction history.

A checked Pauli-flow certificate determines the measurement order and conditional
corrections. NoPauliFlow means the inferred labelled graph has no such witness;
it does not mean that its tensor is zero or cannot be represented another way.
The separate six-label Pauli-flow API still supports other planes structurally.
This extraction API does not reinterpret ZX tensors as XZ/YZ/Z measurements.

## Validated model and ordering

The result exposes commands(), measurements(), flow(), inputs(), outputs(),
resource_qubit(), normalization(), scalar(), and semantics(). Its constructor and
mutable fields remain private. The public facade separates the model, extraction
algebra, and branch rendering; see the [architecture](../architecture.md).

Inputs receive initial resource-wire IDs in source input order. Every noninput
vertex is prepared in |+> using normalized zero preparation and H. Internal graph
edges become CZs. Measurement layers are traversed from earliest to latest, with
NodeId order within a layer. Each measurement angle is the negative of the source
spider phase: source alpha uses the normalized bra

```text
b_s = (<0| + (-1)^s exp(i*pi*alpha) <1|)/sqrt(2).
```

Rendering applies ZPhase(alpha), the outcome-dependent Z, H, then zero projection.
The measured wire is retired. Remaining output phases are applied after all
measurement corrections; moving them earlier would change noncommuting
corrections. Final SWAP commands put the live values in source output order.
Resource-wire IDs describe the initial allocation, before that final permutation.
The complete site table is preserved and preparations remain at the source site;
geometry is not implicitly forgotten.

## Exact normalization

Let n be the number of spider vertices, i/o the input/output counts, and e the
number of internal H edges. The normalized preparation/measurement circuit B_0
has a different magnitude from the ZX tensor. The complete source map is

```text
source.scalar * sqrt(2)^(2*n-i-o-e) * B_0.
```

The result stores this normalization as a GlobalFactor and retains the source
Cyclotomic8 scalar separately. Branch rendering includes both without expanding
large powers. Scalar zero is retained. Diagram::multiply_factor composes a stored
factor atomically; it does not expand coefficients and retains its checked
finite-rational arithmetic limits.

## Phase-sensitive branch feedforward

`to_diagram(limits)` renders all-zero outcomes. `postselected_branch(outcomes,
limits)` renders a selected branch without feedforward, including the same source
normalization; that map generally differs from the source. Outcomes are in
measurements() order, with false selecting b_0 and true selecting b_1. These are
unnormalized linear branch maps, not normalized conditional density states.

`corrected_branch(outcomes, limits)` inserts the conditional Pauli corrections
and their exact global phases. Every completed corrected branch has the same
linear map as the source, including scalar and phase, not merely projective
equality. The branch outcome list must have the correct length or ShapeMismatch
is returned. No random outcomes are generated.

For a target u, extraction forms the graph stabilizer product K_c over the
certificate's correction set using the shared exact Pauli algebra. These
stabilizers fix the prepared resource map even on arbitrary quantum inputs,
because correction sets exclude inputs. Restricting K_c through already measured
vertices gives a signed product on the current and future wires. Past corrections
commute with their fixed Pauli measurements by the flow conditions. Canonical
past X eigenvalues are -1 only at alpha=1; canonical past Y eigenvalues are -1
only at alpha=1/2. Their signs are retained.

If zeta is the resulting sign, and P_u the local anticommuting Pauli, the local
bra identity b_1 P_u = eta b_0 has:

| P_u | eta |
| --- | --- |
| Z | 1 |
| X (Y-axis measurement) | -exp(i*pi*alpha) |
| Y (X-axis measurement) | -i*exp(i*pi*alpha) |

Apply the canonical Pauli product on the future wires and retain global factor
(zeta*eta)^-1. The postmeasurement map is then exactly the canonical b_0 map.
Inducting over measurements proves equality for every selected corrected branch.
Future Y operations include their own canonical phase; replacing Y by XZ would
break this property. Each MeasurementStep records the future corrections and
phase_correction explicitly.

## Bounds, verification, and remaining scope

PatternOptions defaults to the standard PauliFlowLimits, 20000 primitive
operations, 20000000 extraction-work units, standard DiagramLimits, and exact
Verification. Shared adjacency allocation, graph scans, correction products and
output permutation searches are charged before their work. Flow classification,
search and certificate checking have their own flow budgets.

Rendering counts primitive DiagramBuilder operations, not just model commands.
Preparation and measurement therefore cost multiple operations. Chosen nonzero
outcomes and feedforward can require more operations than the canonical branch.
A branch exceeding the stored budget returns ExtractionLimit, never an
uncorrected fallback. Vertex allocation is checked by DiagramBuilder and may
return ConstructionLimit. All failures leave the source graph and pattern intact.

Construction always checks the canonical render. With exact Verification its
matrix, including normalization and source scalar, is compared with the source;
semantics() records that canonical check. NotRequested skips matrix evaluation
explicitly. Unsupported phases and evaluator limits propagate without an implicit
retry. Corrected branches use the checked flow and the algebra above; the
constructor does not enumerate or evaluate all exponentially many branches.

This is extraction into a resource/measurement circuit with explicit ancillas,
postselection, feedforward and branch phases. It is not yet elimination of those
measurements into an ancilla-free unitary gate list, a shot sampler, or an
unconditional mixed-state channel. Existing ExtractedCircuit remains a separate
representation for unitary gate extraction.

Tests compare every branch of small flowable graphs with exact source tensors,
check uncorrected branches against independent phase-shifted graphs, nontrivial
past/local/future Pauli phases, interface permutations, dense negative
normalization powers, scalar zero, geometry, inclusive limits and atomic failure.
General rational phases are additionally cross-checked with explicit approximate
complex evaluation, without presenting it as an exact certificate.

The [Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md) proves that
the corrections above make every branch equal to the source tensor, including the
normalization and the scalar. It does not cover the search, rendering, resource numbering, or
limits.

```sh
cargo run --example measurement_pattern
```
