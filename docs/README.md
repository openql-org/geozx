<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-->

# Documentation

Start with the [project overview](../README.md) for examples of the API. The folder
[examples](../examples) contains a program for most contracts; run one with
`cargo run --example <name>`.

- [Architecture](architecture.md): layers, responsibilities, and boundaries of the source.
- [Command-line guide](cli.md): commands, reports, and limits.
- [Coverage guide](coverage.md): the coverage gate and the mutation checks.
- [Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md): formal proofs and their scope.

## Contracts

A contract defines the meaning of an API, its exactness, its limits, and what it does not
claim. The contracts for ZX diagrams and circuits build on the reference semantics.

### Diagrams

| Contract | Subject |
| --- | --- |
| [Reference semantics](specifications/semantics.md) | Coefficients, spiders, matrices, evaluation limits, adjoints, deferred factors |
| [Rewrites](specifications/rewrites.md) | Audited local rules, reports, and verification |
| [Axioms](specifications/zx-axioms.md) | Published complete sets of axioms, derivations, and lemmas |
| [Completeness and minimality](specifications/zx-completeness.md) | Theory behind the axioms, and what is checked or cited |
| [Graph-like diagrams](specifications/graphlike.md) | Normal form, local complementation, and pivots |
| [Simplification](specifications/simplify.md) | Whole-diagram rules, equivalence, amplitudes, interchange, rank decompositions |
| [Graph phase gadgets](specifications/graph-gadgets.md) | Fusion of gadgets with equal support |
| [Pauli webs](specifications/pauli-web.md) | Stabilizers, detecting regions, and Pauli errors |
| [ZH diagrams](specifications/zh.md) | Diagrams with parameterized H-boxes |

### Circuits

| Contract | Subject |
| --- | --- |
| [Placed circuits](specifications/circuits.md) | Elementary gates and explicit movement of qubits |
| [General gates](specifications/diagrams.md) | Rotations, controlled gates, preparation, and projection |
| [Programs and phase blocks](specifications/phase-gadgets.md) | Program algebra, lowering, and parity-phase optimization |
| [Local optimization](specifications/local-optimization.md) | Cancellation and merging through commuting gates |
| [T reduction](specifications/t-reduction.md) | Third-order identities |
| [Pauli rotations](specifications/pauli-synthesis.md) | Synthesis with fewer CNOT gates |
| [Extraction](specifications/extraction.md) | Circuits from graph-like diagrams |
| [Routing](specifications/routing.md) | Coupling graphs, weighted routing, and block synthesis |
| [OpenQASM 2](specifications/qasm.md) | Supported subset and phase conventions |
| [Classical control](specifications/classical-control.md) | Measurement, reset, and conditional gates |
| [Stabilizer states](specifications/stabilizer.md) | Density states and Clifford comparison |

### Flow and measurement

| Contract | Subject |
| --- | --- |
| [Focused gflow](specifications/gflow.md) | XY-plane flow and its certificates |
| [Pauli flow](specifications/pauli-flow.md) | Flow for six measurement labels |
| [Measurement patterns](specifications/measurement-pattern.md) | Schedules, corrections, and exact branches |

### Geometry and tensors

| Contract | Subject |
| --- | --- |
| [Geometry](specifications/geometry.md) | Sites, transport costs, embeddings |
| [Geometric strategies](specifications/geometric-strategies.md) | Relocation, hubs, metrics, user-defined rules |
| [Quantitative comparison](specifications/quantitative.md) | Directed distance and placed composition |
| [Cut-rank functionals](specifications/spectrum.md) | Families of states and directional integration |
| [Tensor networks](specifications/tensor-network.md) | Placed tensors over exact rings |
| [Shared labels](specifications/arithmetic-tensor.md) | Weighted lengths and two-error bounds |
| [Arithmetic curve](specifications/arithmetic-curve.md) | Closed orbits over primes, local systems, prices, heights, finite models |
| [Topology](specifications/topology.md) | Categories, braids, links, invariants, base change |

## Conventions

These hold in every contract unless it says otherwise.

- Phases and angles are rational multiples of pi. `RationalPhase` is reduced modulo two, and
  `RationalAngle` is not.
- Qubit zero is the most significant bit. Matrices are row-major, with outputs as rows. In
  classical registers, bit zero is the least significant, as in OpenQASM.
- Gates are listed in application order, while `a.compose(&b)` applies `b` first.
- Limits are inclusive. Exhaustion is a typed error or a reported stop reason. Work units
  measure the effort of one algorithm, not time.
- An operation that returns an error leaves its input unchanged.
- Names such as InvalidQubit are variants of `geozx::Error`. The API documentation, which
  `cargo doc --open` builds, describes each of them.
- "Exact" refers to equality including the scalar. `Verification::NotRequested` skips the
  comparison of matrices, and reports say so.
