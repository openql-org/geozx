<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-->

# Lean verification workspace

This optional workspace verifies mathematical identities independently of Rust
execution. It is not a proof of the Rust source, compiler, evaluator, limits, or
floating-point algorithms, including the binary64 evaluation of distances. The Rust core
remains std-only; Lean is not a runtime or Cargo build dependency.

## Build and audit

Install elan using the [official Lean installation guide](https://lean-lang.org/install/manual/).
It selects the toolchain pinned in lean-toolchain. The first command below downloads prebuilt
Mathlib modules.

```sh
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true GeoZX.lean
```

From the repository root, `python3 scripts/check_formal.py` builds all modules, compiles
GeoZX.lean and compares its `#print axioms` output with obligations.json. Missing or
unregistered output, unexpected axioms and compiler failures are errors. So is a theorem that
is neither registered nor named anywhere else in the Lean files, such as a new result without
an audit. Standard axioms permitted are propext, Quot.sound and Classical.choice. In particular
sorryAx, custom axioms and native reduction axioms are rejected. This audit checks reported
dependencies; it is not a formal proof that a theorem states the intended contract.

## Files

| File in GeoZX/ | Subject | Contracts in docs/specifications/ |
| --- | --- | --- |
| Tensor, Cyclotomic | Diagram tensors, spider entries, coefficients | semantics |
| PhaseGadget | Fusion of phase gadgets | graph-gadgets |
| Program | Gates, adjoint, composition, tensor product | phase-gadgets, circuits |
| Routing | Direction lowering and routed programs | routing |
| Elimination | Local complementation and pivot | graphlike |
| GFlow, PauliFlow | Corrected measurement branches | gflow, pauli-flow, measurement-pattern |
| PauliRow, Stabilizer | Pauli products and tableaus | stabilizer |
| Rewrites | Local rules and normalization steps | rewrites, graphlike |
| Geometry | Ideal costs and cost intervals | geometry, quantitative, geometric-strategies |
| CutRank | Cut ranks of state families | spectrum |
| Synthesis | Gate constructions, phase blocks, extraction steps | diagrams, phase-gadgets, extraction |
| PauliRotation | Rotations about Pauli axes | pauli-synthesis |
| PauliWeb | Stabilizer equations and errors | pauli-web |
| ZH | Sums of ZH rules and a rank bound | zh |
| ArithmeticCurve | Harmonic vectors, semidefinite forms, groupoids, Frobenius, thresholds | arithmetic-curve |

[obligations.json](obligations.json) lists the main theorems with their Rust files and scopes;
the other theorems are steps of their proofs. Each section below ends with the parts that are
not proved.

## Baseline examples

GeoZX.lean provides small, kernel-checked examples:

- CNOT involution and three-CNOT SWAP on the complete two-qubit basis.
- Normalized H tensor H involution and CNOT direction reversal using exact dyadic
  matrices, including normalization and global factor through entrywise equality.
- Parity-phase multiplication and normalized gadget multiplication for an abstract
  commutative multiplicative scalar model with explicit assumptions.
- Involution of reverse-and-map list adjoint given an involutive gate adjoint.

Dyadic matrix equivalence is defined by exact integer cross multiplication; there
is no numerical tolerance or equality only up to phase. List reversal does not prove
Rust control flow correct.

## Phase-gadget semantics

GeoZX/Tensor.lean, GeoZX/PhaseGadget.lean and GeoZX/Cyclotomic.lean prove the contract in
docs/specifications/graph-gadgets.md over the complex numbers:

- `Diagram.tensor` contracts one independent bit per internal edge end, using the
  contract's Z-spider and normalized H entries. `Diagram.tensor_eq_sum_term` proves that
  this equals one summed bit per spider.
- `axel_leaf_sum` proves the axel/leaf sum with its factor `sqrt(2)^(1-k)`.
- `Diagram.IsGadget.disjoint` proves that equal nonempty supports and distinct leaves
  give four distinct vertices, none in the support.
- `Diagram.equal_support_fusion` and `Diagram.zero_sum_cancellation` prove equality of the
  complete tensors, scalar included, before and after the graph change.
- Cyclotomic.lean interprets the four coefficients and dyadic exponent as a complex
  number, with products, `sqrt(2)`, its inverse and quarter phases.

Hypotheses and model:

- Finite linearly ordered vertices; a simple graph of Z spiders with normalized H edges.
  Every other spider, phase, edge, boundary attachment and complex scalar is arbitrary.
  The order only selects one orientation of each edge.
- Real phases in units of pi. The fused phase may be any representative modulo two.
- Zero-phase axels, degree-one leaves, one common nonempty support, distinct leaves and
  no boundary attachment on either pair. Nonzero leaf phases are not needed.
- Ordered output and input bit tuples. `msbIndex` below packs a tuple into a matrix
  index; it is not composed with the diagram theorems. Plain boundary edges are contracted by
  definition.

Not proved: that the Rust recognizer establishes these hypotheses, that its mutation
produces the modeled graph, rational phase reduction, bounded i128 arithmetic, sites and
layout, the Rust split of a graph's scalar into an expanded coefficient and a factored
global factor (the model has one complex scalar), traces, repeated fusion, stop reasons or
resource limits. Reading the Rust code against the model is not a refinement proof.

## Gate and Program algebra

GeoZX/Program.lean proves the program contract in docs/specifications/phase-gadgets.md and
the gate conventions in circuits.md, for every finite width including zero:

- Gates denote complex matrices acting on their wires with identity spectators. Gate
  adjoint is the conjugate transpose, and every gate is unitary.
- `Program.adjoint_matrix`, `Program.compose_matrix` and `Program.tensor_matrix` give the
  conjugate transpose, the product with the right operand applied first, and the Kronecker
  product with the left operand on the more significant wires.
- `Program.adjoint_is_inverse_iff`: the adjoint is an inverse exactly when the complete
  scalar has norm one. Conjugation is not scalar inversion.
- `msbIndex` puts wire zero in the most significant bit. It is injective, below `2^n`, and
  splits as the Kronecker index does.
- `xSpider_two` and `cnot_spiders` derive the XPhase and CNOT entries from spider tensors,
  including the CNOT scalar `sqrt(2)`.

Gates have valid operands and distinct CNOT wires by construction. Phases are real numbers
in units of pi, so negation needs no canonical representative; `Gate.phase_matrix_periodic`
covers reduction modulo two. One complex scalar stands for the Rust coefficient times its
global factor; `factorValue_mul` and `star_factorValue` cover the factor's own algebra.

Not proved: that Rust validates operands as modeled, its limits, preflight order and typed
errors, bounded arithmetic, conversion of programs to diagrams or graphs, and gate or T counts.
[Gate constructions and phase blocks](#gate-constructions-phase-blocks-and-extraction-steps)
have their own section.

## Routing

GeoZX/Routing.lean proves the correctness part of docs/specifications/routing.md for every
finite width, with arbitrary spectator wires:

- `lowerCnot_matrix` and `lowerSwap_matrix`: a CNOT or SWAP lowered to native directions by
  H conjugation keeps its exact matrix, without an extra scalar.
- `routeCnot_matrix`: forward SWAPs, the local CNOT and reversed SWAPs equal the logical
  CNOT, so every intermediate wire returns to its place.
- `Program.route_matrix` and `Program.route_native`: a routed program keeps its complete
  matrix, scalar and wire order, and every CNOT has a native direction.
- `routeCnot_count`: `1 + 6(d-1)` CNOTs for a path with `d - 1` intermediate vertices.
- `Program.exists_routable`: weak connectivity of the operands is enough for such paths.

The native direction relation is arbitrary; existence of paths also assumes no self-loops.
Each path must follow weakly connected, distinct consecutive wires and avoid the target
before its end. Paths may otherwise repeat vertices. H is available on every wire.

Not proved: that the Rust breadth-first search returns an admissible path or a shortest one,
its tie-breaking, NoRoute behavior, topology construction, limits, work accounting, H and
SWAP report counts, and verification bases.

## Local complementation and pivot

GeoZX/Elimination.lean proves the elimination identities in docs/specifications/graphlike.md
for complete diagrams of any finite size, using the same `Diagram.tensor` as above:

- `Diagram.local_complement_tensor`: deleting a spider, complementing its neighborhood and
  subtracting its phase from each neighbor preserves the tensor with multiplier
  `(1 + exp(i pi alpha)) sqrt(2)^(E_after - E_before)`.
- `Diagram.pivot_tensor`: deleting an adjacent pair preserves the tensor with multiplier
  `2 (-1)^(ab) sqrt(2)^(E_after - E_before)`. Shared neighbors receive the extra unit phase,
  and an edge between two shared neighbors is unchanged (`Diagram.pivotGraph_shared`).
- `complement_factor_half`, `complement_factor_three_half` and `pivot_factor` give the same
  multipliers as a power of `sqrt(2)` and a phase.

The edge counts are the numbers of undirected edges of the source and result graphs, so
edges removed by complementation or toggling are accounted for by the proof.

Hypotheses: the deleted spiders have no boundary attachment. Local complementation needs
phase `1/2 + k` for an integer `k`; pivot needs an adjacent pair with integer phases. All
other phases, edges, attachments and the scalar are arbitrary. Result phases are real sums;
`Diagram.tensor_phase_mod_two` covers their reduction modulo two.

Not proved: that the Rust edge toggles and phase updates produce the modeled graph, target
validation, normalization to graph-like form, `reduce` ordering, termination and stop
reasons, atomic commit, limits and bounded arithmetic.

## Focused XY gflow

GeoZX/GFlow.lean proves that a gflow certificate of docs/specifications/gflow.md makes the
measurement pattern deterministic, using the same `Diagram.tensor` as above:

- `Diagram.IsGFlow` states the certificate conditions: layer zero is exactly the outputs, and
  each correction set avoids inputs, lies in smaller layers and has odd neighborhood `{u}`
  among measured vertices.
- `Diagram.run` prepares noninputs in `|+>`, applies CZ on edges, then measures one wire at a
  time with the bra `(<0| + (-1)^s exp(i pi alpha) <1|)/sqrt(2)`. Outcome one is followed by
  Z on the remaining odd neighborhood, X on the correction set and a sign.
- `Diagram.gflow_sound`: for every outcome assignment, the corrected run with output phases
  and factor `scalar sqrt(2)^(2|V|-i-o-E)` equals the source tensor, not merely up to phase.
- `Diagram.project_tensor`: without corrections, a selected branch is the source with pi
  added to the phase of every vertex measured with outcome one.
- `Diagram.correction_support`: corrections touch only wires that are not yet measured.

Hypotheses: finite simple graph, arbitrary real phases and scalar, injective input and output
attachments, and any order that visits larger layers first. Inputs and outputs may have
different numbers. Existence of a gflow is assumed, not derived.

Not proved: the Rust search, its completeness and NoFlow results, the validator's agreement
with `Diagram.IsGFlow`, storage of layers as lists, limits, and circuit extraction. Outcomes are
selected linear maps, not probabilities.

## Pauli flow for XY, X and Y labels

GeoZX/PauliFlow.lean proves the feedforward contract of docs/specifications/measurement-pattern.md
with the same preparation, measurement and normalization as the gflow model:

- `Diagram.IsPauliFlow` states the conditions of docs/specifications/pauli-flow.md for labels
  inferred from phases: integer phases are X, odd half-integer phases are Y, others are XY.
  Correction sets may contain the target and vertices that are already measured.
- `Diagram.pauliCorrect` applies canonical Paulis (`Y = iXZ`) on unmeasured wires and the factor
  `(zeta eta)^-1`, with zeta and eta as in the contract. `Diagram.pastSign_sq` shows that zeta
  is a sign, and `Diagram.local_angles` gives eta as the angles `alpha + 1` and `alpha + 3/2`.
- `Diagram.pauli_flow_sound`: every corrected branch equals the source tensor exactly.
- `Diagram.IsGFlow.isPauliFlow` and `Diagram.pauli_flow_strict`: focused XY gflow is a special
  case, and some diagrams have only a Pauli flow.

The other hypotheses are those of the gflow section. Existence of a flow is assumed.

Not proved: labels XZ, YZ and Z; the Rust search, its completeness and NoFlow results; the
validator's agreement with `Diagram.IsPauliFlow`; rendering, resource numbering, final swaps,
limits and bounded phase arithmetic.

## Pauli rows and stabilizer tableaus

GeoZX/PauliRow.lean and GeoZX/Stabilizer.lean prove docs/specifications/stabilizer.md for every
finite width:

- A row `i^p X^x Z^z` denotes a complex matrix. Row product, commutation parity, exported sign,
  and the H, S, ZPhase(k/2), XPhase(k/2) and CNOT updates agree with matrix products exactly.
- `PauliRow.generatorProduct_eq` and `PauliRow.pastSign_eq_row` compute the axes and the factor
  zeta of the Pauli-flow section from the product of graph generators.
- `Tableau.deterministic_value`, `Tableau.random_value` and `Tableau.random_probability` give
  expectations and branch probabilities; `Tableau.Dual.postselect` and
  `Tableau.Stabilizes.postselect` justify the measurement update.
- `Tableau.density_unique`: a tableau determines one density state.
- `Tableau.unitary_unique`: equal images of every X_i and Z_i imply equality of unitaries up to
  one scalar of norm one.

Hypotheses: rows satisfy the dual commutation relations, which hold initially and are preserved
by every update. Selected observables square to one, and are Hermitian for the probability;
canonical Paulis satisfy both.

Not proved: storage as Boolean vectors and bytes, budgets, error returns, atomicity, and the
use of the state-equality query on two different generator bases beyond `Tableau.density_unique`.

## Local rewrites and normalization

GeoZX/Rewrites.lean proves the tensor identities of docs/specifications/rewrites.md: fusion of
either color, identity, HH, Hopf and bialgebra, with their scalars, and the color change,
parallel-edge and self-loop steps of docs/specifications/graphlike.md. Fusion, Hopf and color
change allow any number of external legs. `replace_in_context` lifts an identity to any
surrounding contraction.

Not proved: that Rust matching establishes the local shape, graph mutation, incidence order,
stale matches, traces, transactions, and termination of `simplify` and `normalize`.

## Ideal geometry and directed cost

GeoZX/Geometry.lean covers exact real costs in docs/specifications/geometry.md, quantitative.md
and geometric-strategies.md: direct and same-site transport, isometric embedding, additivity,
independence of the order of terms, the directed distance with its triangle inequality and
composition bound, and the inference from enclosing intervals to a strict decrease.

Rounded operations enter only as hypotheses. Not proved: that binary64 `next_down` and `next_up`
give those inequalities, compensated sums, estimates, tolerances and optimality.

## Cut ranks

GeoZX/CutRank.lean proves the complex flattening ranks in docs/specifications/spectrum.md:
`graph_state_cut_rank`, `graph_cut_rank` with shared copies, and `css_cut_rank` for a jointly
injective pair of restrictions. The first allows arbitrary phases inside each side.

Not proved: Rust row elimination, recognition of a graph as one of these families, projection
integrals, sampling and floating-point results.

## Gate constructions, phase blocks and extraction steps

GeoZX/Synthesis.lean proves entries of RZ, RX and U3 with exact global phases, controlled phase,
CZ, RZZ and controlled U3 constructions, the ancilla-free many-control phase, the closed phase
component and zero preparation. Controlled constructions are stated for each control bit.
`PhaseBlock.resynthesis` justifies merging parity phases in CNOT/ZPhase blocks.
`frontier_row_addition` and `frontier_advance` are two single steps of
docs/specifications/extraction.md, with the edge-count scalar.

Not proved: the ancilla ladder for large controls, controlled SWAP, RXX as a separate statement,
conversion of a complete Program to a diagram, CNOT synthesis of a linear map, acceptance
policies, and the complete extraction loop, its termination or its stalled cases.

## Rotations about Pauli axes

GeoZX/PauliRotation.lean proves the model of docs/specifications/pauli-synthesis.md for every
finite width and all real phases:

- `pauli_rotation_form`: a gate list equals its Clifford gates, in order, after exactly one
  Pauli rotation for each other gate, without a lost scalar.
- `emit_gate`, `rotation_neg` and `rotation_exchange`: a gate emitted at the inputs, a negative
  axis with its global phase, and the exchange of rotations about commuting axes.

Rust compares only the Clifford parts of source and result, so correctness of the rotations
depends on these statements. Not proved: the search, its termination, the reduction of the
Clifford operator, gate counts and limits.

## Pauli webs

GeoZX/PauliWeb.lean proves docs/specifications/pauli-web.md for spiders of both colors with any
number of legs, parallel edges, self-loops and real phases:

- `WebDiagram.Web.sound`: a web is an exact equation of the tensor with Pauli operators on the
  boundary. `WebDiagram.Web.region_zero` covers closed webs with a factor other than one.
- `WebDiagram.move_errors` moves errors to the boundary with their factor, and
  `WebDiagram.Web.syndrome_zero` shows that a violated region makes the tensor zero.

Edges are Plain or H, and every boundary leg belongs to a spider. Identity and H nodes are not
modeled; they equal two-legged spiders and H edges. Not proved: completeness of the
stabilizers, the solver, agreement of its phase exponent with `Web.factor`, and that None is
returned only if the syndrome is not empty.

## ZH sums and rank bounds

GeoZX/ZH.lean proves the sums behind the rules of docs/specifications/zh.md over any commutative
ring: `box_fusion`, `hyperpivot_sum`, `complement_sum`, and the expansion of a parity into boxes
(`parity_polynomial`, `parity_boxes`, `parity_box_trivial`). `rank_reduction_le` and
`shared_label_bound` prove that ranks over a residue field are lower bounds.

Not proved: rules on complete placed diagrams, the remaining elementary rules, the search,
conversion to and from ZX, and the homomorphism from Z[w] to F_2, which is a hypothesis.

## Finite models for arithmetic curves

GeoZX/ArithmeticCurve.lean proves statements of docs/specifications/arithmetic-curve.md:

- `harmonic_iff` and `existsUnique_harmonic`: for spaces A -> B -> C with any positive definite
  metrics over an ordered field, the kernel of the Laplacian has d x = 0 and d* x = 0, and every
  cohomology class contains exactly one harmonic vector. An empty A or C gives the ends of a
  complex.
- `accepts_iff`: symmetric elimination accepts a symmetric matrix of any size exactly if its form
  takes no negative value.
- `trace_transfer_pow` and `cardinality_eq`: traces of transfer matrices count weighted closed
  walks, and the cardinality of an action groupoid is |X| / |G|.
- `det_permutation`: det(1 - z P) of a permutation is the product of 1 - z^f over its cycles of
  length f. `transfer_single` identifies these matrices with transfer matrices.
- `det_frobenius`: translation by an element of order f in a finite group H gives
  (1 - z^f)^(|H|/f). H is the Galois group at an unramified prime, and its quotient by inertia
  otherwise.
- `threshold_iff`, `threshold_numerator` and `threshold_denominator`: the comparison of an error
  with 2^(-n/m) is equivalent to a comparison of integers.

Not proved: the quotient metric and the projection of a form, Betti numbers as differences of
ranks, Gaussian elimination, the characteristic polynomial algorithm, checks of group tables, the
splitting of primes in number fields, integer ranges, and bits in binary64.

## Functions without proofs of their own

Block routing changes the order of CNOT and phase gates inside blocks, which
`PhaseBlock.resynthesis` covers, and Rust verifies the complete result by default. Equality of
diagrams with Boolean variables is decided by exact evaluation, and conditional gates are finite
matrix identities, tested in random programs for every outcome. These parts have no proofs.

The following parts have no proofs either. Their contracts describe the tests and the exact
checks in Rust.

- Whole-diagram simplification as a procedure, phase teleportation, decompositions into
  Clifford diagrams, equivalence checking, and rank-width search. Single steps are covered above.
- Third-order T reduction and the local gate optimization.
- Weighted routing and retained placements.
- Braids, link invariants, Khovanov homology, Yang-Baxter operators, and knot groups.
- Enumeration of closed orbits, periods, local systems, Euler products, prices, heights, residues,
  and circle spectra of arithmetic curves, and every theorem of the preprint.
- Tensor networks, their placement, and the two-error bound of shared labels.
- The axioms of complete ZX-calculi beyond the local rules above, and the theorems about
  completeness and minimality.
- OpenQASM, graph interchange, and the command line.

## Changes

New proofs must retain the intended tensor convention, explicitly record their
hypotheses, and separate pure mathematics from implementation correspondence.

Mathlib is a dependency of this workspace only. lakefile.toml and lake-manifest.json pin
the revision, whose toolchain must equal lean-toolchain; update them together.

The separate formal CI workflow installs the pinned toolchain and runs the same build and audit.
