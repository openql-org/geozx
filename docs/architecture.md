<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-->

# Architecture

GeoZX is a std-only Rust library with a thin command-line program. This document describes
how the source is divided, which part owns which responsibility, and which boundaries a
change must keep. The meaning of each operation is defined in the
[contracts](README.md#contracts), not here.

Three principles explain most of the structure:

- **One type for each meaning.** Placed graphs, gate programs, density states, link diagrams,
  tensor networks, and ZH diagrams have different semantics. They are separate types with
  explicit conversions, not variants of one graph.
- **Exact by default.** Scalars, phases, and global factors are never dropped. An unsupported
  or too large computation is a typed error. Floating-point results have their own functions
  and are labelled as estimates.
- **Bounded and atomic.** Searches and evaluations take explicit limits. The error for an
  exceeded limit holds the name of the option to raise, which `Error::limit` returns. A failed
  operation leaves its input unchanged and returns no partial result.

## Layers

```mermaid
flowchart BT
  algebra[algebra]
  subgraph core [Core layers, private]
    direction LR
    semantics[semantics]
    metric[metric]
    zx[zx]
    circuits[circuits]
  end
  core --> algebra
  category[category] --> core
  topology[topology] --> category
  tensor_network[tensor_network] --> core
  arithmetic_tensor[arithmetic_tensor] --> tensor_network
  arithmetic_curve[arithmetic_curve] --> representation
  zh[zh] --> arithmetic_tensor
  representation[representation] --> topology
  representation --> tensor_network
  cli[cli] --> topology
  cli --> core
```

An arrow points from a layer to one that it uses. Arrows implied by others are omitted; the
table lists all direct uses. Every layer also uses `error`.

| Layer | Contents | Uses |
| --- | --- | --- |
| `algebra` | Numbers, phases, rings, polynomials, free groups, presentations, binary and Pauli algebra, seeded random numbers | nothing |
| `semantics` | Exact and approximate evaluation of graphs, matrices, evaluation limits | algebra, zx graph records |
| `metric` | Spaces and sites, transport costs, quantitative comparison, cut-rank functionals, hub strategies | algebra, semantics, zx |
| `zx` | Graphs, rewriting, simplification, flow, extraction, patterns, Pauli webs, interchange | algebra, semantics, metric, circuits |
| `circuits` | Gates, diagram construction, programs, optimization, routing, stabilizer states, QASM | algebra, semantics, metric, zx |
| `category` | Traits for monoidal categories and functors, instances for Matrix and Program | circuits, semantics |
| `topology` | Braids, link diagrams, knot groups, bracket and Jones polynomials, Khovanov homology | algebra, category, semantics |
| `tensor_network` | Placed tensors with arbitrary axis dimensions over exact rings | algebra, metric, semantics, zx graph records |
| `arithmetic_tensor` | Products of placed shared labels, weighted lengths, two-error bounds | algebra, metric, semantics, tensor_network |
| `arithmetic_curve` | Closed orbits of abelian number fields, local systems, Galois representations, finite Euler products, elementary divisors, local prices, heights, action groupoids, cochain complexes, circle spectra | algebra, category, representation, semantics, tensor_network, topology, zx graph records |
| `zh` | Placed ZH diagrams over exact rings, their rules and conversions | algebra, metric, semantics, zx graph records, tensor_network, arithmetic_tensor |
| `representation` | Yang-Baxter operators, functors out of braids, linear maps, the binary census | algebra, category, circuits, semantics, tensor_network, topology |
| `cli` | Argument parsing, command orchestration, input and output | algebra, circuits, semantics, topology, zx |

Outside the core, `semantics` is mostly used for `EvaluationLimits`; `topology` uses only its
private disjoint-set structure.

### The core layers

`semantics`, `metric`, `zx`, and `circuits` group related files but depend on each other:
evaluators read graphs, graphs carry sites, audited rewriting calls evaluators, and extraction
emits gates. They are therefore private. Each public module inside them has exactly one path
at the crate root, such as `geozx::graphlike`, which does not name the layer. A file can move
between these layers without a change of the public API. `algebra` is public, and its number,
matrix, and Pauli modules are also available at the crate root.

The cycle between layers does not extend to the basic records. `space` depends on no other
core module. `graph` uses only `algebra`, `space`, and the private `construction` records, and never
calls a planner, an evaluator, or a rewriting algorithm.

The layers above the core are public modules. The core uses none of them.

## Module responsibilities

| Area | Modules | Responsibility |
| --- | --- | --- |
| Exact algebra | `phase`, `angle`, `scalar`, `global_factor`, `binary`, `pauli`; `algebra::{ring, laurent, free_group, presentation}` | Checked finite arithmetic, one Pauli multiplication convention, ring homomorphisms |
| Graph kernel | `graph`, `space` | Identifiers, incidences, ordered boundaries, sites, validated structure, atomic commits |
| Evaluation | `contraction`, `tensor`, `numeric` | Exact contraction, a reference enumeration, approximate complex evaluation |
| Construction | `circuit`, `diagram`, `program` | Placed circuits, general operations on diagrams, unplaced gate programs |
| Audited rewriting | `rewrite` with `axiom` and `extension` | Matching, certificates, replayable derivations, user-defined rules |
| Whole diagrams | `graphlike`, `simplify`, `extraction`, `graph_gadget`, `boolean_diagram` | Normal forms, simplification, equivalence, amplitudes, extraction, classical variables |
| Flow and patterns | `gflow`, `pauli_flow`, `measurement_pattern` | Search, independent certificate checks, measurement schedules |
| Diagram analysis | `pauli_web`, `rank_width`, `interchange` | Stabilizers and detecting regions, rank decompositions, JSON, DOT, and SVG |
| Program optimization | `optimization`, `phase_gadget`, `phase_teleportation`, `t_reduction`, `pauli_synthesis` | Local identities, parity blocks, phase merging, third-order identities, resynthesis |
| Other program domains | `stabilizer`, `dynamic_program`, `routing`, `qasm`, `generate` | Density states, measurement and control, coupling graphs, OpenQASM 2, random programs |
| Geometry and cost | `geometry`, `geometric`, `quantitative`, `spectrum` | Transport costs, hub realizations, directed distances, cut-rank functionals |

### Shared private modules

These modules hold what several features need. A feature must use them instead of a second
implementation.

| Module | Shared content | Used by |
| --- | --- | --- |
| `circuits/construction` | Records of a planned gate, wire, or patch, without planning | `graph`, `circuit`, `diagram` |
| `circuits/lowering` | Decomposition of unitary operations into gates, with phases | `diagram`, `program` |
| `circuits/phase_polynomial` | Sums of parity phases, third-order search, CNOT synthesis | `t_reduction`, `zx/net` |
| `zx/net` | Mutable simplification engine with work queues | `simplify`, `extraction`, `phase_teleportation`, `t_reduction`, `pauli_synthesis`, `pauli_web` |
| `zx/open_graph` | Bounded index, adjacency, and ordered boundary view of a GraphLike | `gflow`, `pauli_flow`, `measurement_pattern`, `graph_gadget` |
| `semantics/disjoint_set` | Union of equal variables | `contraction`, `zx/net`, state import, `topology` |
| `algebra/random` | Seeded SplitMix64 sequence | `generate`, `rank_width`, `spectrum` |

## Main paths

```mermaid
flowchart LR
  QASM[OpenQASM 2] --> Program
  QASM --> Diagram
  QASM --> Dynamic[DynamicProgram]
  Dynamic -->|to_diagram| Boolean[BooleanDiagram]
  Boolean -->|substitute outcomes| Graph
  Program -->|to_diagram| Diagram
  Diagram -->|to_factored_graph| Graph
  Graph -->|normalize| GraphLike
  GraphLike -->|find flow| Pattern[Measurement pattern]
  Graph -->|simplify| GraphLike
  GraphLike -->|extract| Program
  Program -->|optimize, route| Program
  Program --> QASM
  Graph -->|evaluate| Matrix
  Graph -->|from_graph| Network[Tensor network, ZH, cut state]
  Braid -->|functor| Program
  Braid -->|functor| Matrix
```

This diagram shows conversions of data, not dependencies.

### Construction

Planning and mutation are separate. `circuit` and `diagram` plan a gate, check operands,
sites, limits, identifiers, and arithmetic, and collect the changes in a construction record.
`graph` then commits the record. No prefix of a failed operation remains, and the kernel does
not depend on the builders.

The `lowering` trait owns the identities that decompose unitary operations. `diagram` and
`program` implement it as sinks with their own placement, budgets, and storage of the global
factor. A `Diagram` keeps its own forms of CZ and SWAP and uses projected ancillas for long
control lists. A `Program` has no projection and lowers such gates without it. Neither sink
repeats the matrix formulas of the other.

### Two rewriting engines

| | `rewrite` | `zx/net` |
| --- | --- | --- |
| Input | Any placed graph | Diagrams on one site |
| Keeps | Identifiers, sites, layout | Ordered boundaries and the exact scalar |
| Evidence | A report and certificate for each step | Counts of applied rules |
| Verification | After each step, by default | Once for the complete result, if requested |
| Purpose | Audits, geometry, derivations | Simplification at scale |

A sequence in `rewrite` examines again only the places near the last change, and the report of
a step lists only what changed. Neither may grow with the rest of the graph, so a new rule must
state which nodes and edges its match depends on.

`graphlike` is the common normal form. Its own `reduce` keeps identifiers and reports each
elimination. `simplify` and `extraction` load a graph into `zx/net`, which drops identifiers.
See [rewrites](specifications/rewrites.md) and [simplification](specifications/simplify.md).

User-defined rules in `rewrite::extension` pass a separate transaction boundary. They do not
extend the fixed set of built-in matches.

### Evaluation and scalars

A graph multiplies its tensor by a `Cyclotomic8` coefficient and a deferred `GlobalFactor`.
Every consumer of a graph, diagram, or program must use both parts. Structural algorithms do
not expand the factor, so a large power of sqrt(2) alone does not make them fail.

`contraction` is the default evaluator, and `tensor` contains an independent enumeration for
cross-checks. `numeric` uses the same contraction with complex floating-point coefficients
and is called only on request. See the [reference semantics](specifications/semantics.md).

### Flow and measurement patterns

`open_graph` is built only from a validated GraphLike, and its allocation is checked first.
Callers supply their budget and their limit error, so an exhausted budget is never reported as
missing flow. Search and certificate validation are separate functions, and the validators do
not call the solvers.

`measurement_pattern` has three private files. `model.rs` defines the immutable pattern,
`extract.rs` derives the resource, order, and corrections from a checked Pauli flow, and
`render.rs` writes one branch as a diagram. Rendering does not search for flow. New
serializers or executors should read the model.

Pauli-flow labels describe an open graph; they do not change the tensors of spiders.
Extraction therefore supports the XY plane of ordinary Z spiders, with X and Y as special
cases. Other planes need their own measurement representation first.

### Programs and routing

A `Program` is unplaced. Its wire indices are not sites, and coupling costs are not distances.

`routing` has a router for unit costs in `route.rs`, one for integer costs in `weighted.rs`,
and block synthesis in `blocks.rs`. `topology.rs` and `weighted_topology.rs` hold immutable
coupling maps, which never call a router. All three strategies use the builder and verifier of
`route.rs`, including its lowering of reversed CNOT gates.

Optimizers accept a program and return a new one. They do not call each other, with one
exception: block routing applies local optimization to its candidates. Other sequences, such
as the one in the command `optimize`, are chosen by the caller.

### Geometry and states

Only explicit operations change or forget positions. `geometry` supplies metrics, estimates,
and outward-rounded Euclidean bounds. `geometric` realizes a multisite diagram at a chosen hub,
so that single-site algorithms can run on it while all boundary sites are kept.

`spectrum` evaluates cut-rank functionals. A graph is imported only if it belongs to a
recognized family of states. `tensor_network` supplies exact ranks of general tensors to the
same functional.

### Topology and other tensors

A `Graph` records connectivity and cannot store which strand passes over another. Braids and
link diagrams are therefore separate types that reach matrices, programs, and graphs only
through functors. Invariants are computed over Z[A, A^-1] and specialized by explicit ring
homomorphisms. See [topology](specifications/topology.md).

Tensors with arbitrary axis dimensions and H-boxes with ring parameters are not graphs
either. [Tensor networks](specifications/tensor-network.md) and
[ZH diagrams](specifications/zh.md) have their own types and conversions.

### Command line

The binary owns only the standard streams and the exit code. `cli::run` accepts injectable
streams and separates parsing, orchestration, and input. Commands call public functions of the
core and contain no second implementation of gates, routing, extraction, or scalars. Reported
export costs are read back from the program that was written. By default the written QASM
omits the global phase, which has no gate of its own in OpenQASM 2; the report always has the
exact scalar. See the [CLI guide](cli.md).

## Semantic boundaries

- Graphs and diagrams denote linear maps, including the scalar and the global phase.
- A `StabilizerState` denotes a normalized density operator. Its equality, and the comparison
  of Clifford programs up to a global phase, never replace equality of matrices.
- A `CutState` and its functional describe ranks of a state, not a realization or its cost.
- Approximate evaluation is never a certificate and never a silent fallback.
- An undecided or stalled result is not evidence of inequality or impossibility.

## Tests

Tests of private state are in `tests/unit` and are included by the module that they test, so
that `src` contains only core code. Integration tests use the public API and share code in
`tests/common`; expected matrices from outside are in `tests/fixtures`. The
[coverage guide](coverage.md) describes the coverage gate and the mutation checks, and the
[Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md) lists the
identities that are proved independently.

## Adding a feature

1. Write or extend a contract, and add a new one to the [index](README.md#contracts).
2. Put the code in the layer that owns its representation. Create a new type if the meaning is
   new, with explicit conversions.
3. Use the shared private modules, and add no dependency on an existing ZX engine.
4. Keep operations atomic, boundaries ordered, and positions explicit. Account for every
   scalar.
5. Give each search or evaluation inclusive limits and a typed error for exhaustion.
6. Test against independent expected values, invalid input, and exact limits.
7. Add a runnable example, and run it in `.github/workflows/verify.yml`.
8. Add typical mistakes, such as a lost scalar or a wrong sign, to
   `scripts/mutation_smoke.py`, with the test that must detect each of them.
9. Describe the result for users in [CHANGELOG.md](../CHANGELOG.md).

Split a module into model, algorithm, and rendering files when these have separate
responsibilities. The checks are listed in
[CONTRIBUTING.md](../CONTRIBUTING.md#checks-every-change-must-pass).
