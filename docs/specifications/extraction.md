<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Circuit extraction

Extraction writes a diagram as H, ZPhase, and CNOT gates with an exact scalar. It reads only
the graph, not the history of its construction. One procedure is available in three forms:

| API | Input | Result |
| --- | --- | --- |
| `extraction::extract` | A [graph-like diagram](graphlike.md), not simplified further | `ExtractedCircuit`, which keeps the site |
| `extraction::extract_certified` | The same | The circuit and a checked [XY gflow](gflow.md) |
| `simplify::extract_program` | Any diagram on one site | An unplaced `Program` |

`simplify::resynthesize` combines [simplification](simplify.md) and extraction. A diagram needs
as many inputs as outputs; otherwise the result is BoundaryTypeMismatch.

## Procedure

The procedure works backwards from the outputs. The frontier consists of the spiders at the
outputs. Every input and output first gets a zero-phase spider of its own. The following steps
repeat until no frontier spider has a neighbor inside the diagram:

1. **Clean.** An H edge at an output becomes an H gate, and the phase of a frontier spider
   becomes a ZPhase gate. An H edge between two frontier spiders becomes a CZ gate, written as
   H, CNOT, H. A normalized H edge is CZ / sqrt(2), so the scalar is multiplied by `1/sqrt(2)`.
2. **Gadgets.** If a frontier spider that has not reached an input is next to the axel of a
   phase gadget, a pivot of the two turns the gadget into ordinary spiders.
3. **Advance.** If a frontier spider has exactly one neighbor, the wire moves to this neighbor,
   and one H gate is emitted.
4. **Eliminate.** If neither step applies, the adjacency between the frontier and its neighbors
   is reduced over GF(2). Among the combinations of rows with a single neighbor, the one with
   the fewest additions is applied.

Adding the row of wire b to the row of wire a corresponds to a CNOT with control a and target
b after the remaining diagram. It multiplies the scalar by `sqrt(2)^(E_after - E_before)`,
where E counts normalized H edges.

At the end each wire joins one input to one output. The remaining permutation is written with
three CNOT gates for each exchange, never dropped. Equal neighboring H or CNOT gates cancel
while gates are collected, and the collected list is reversed into application order.

An isolated spider without a boundary is the number `1 + exp(i pi phase)`. Its phase must be a
multiple of 1/4; otherwise the result is UnsupportedPhase. A zero scalar is kept and does not
skip any check.

ExtractionStalled means that no combination of rows has a single neighbor, or that other parts
of the diagram remain. It does not prove that the map is not unitary, that a flow is missing,
or that another method would fail. The procedure is not complete for unitary diagrams.

## Result

`ExtractedCircuit` has `gates()`, `scalar()`, `factor()`, and `sites()`. The scalar and the
factor together are the complete multiplier, so the map can be a multiple of a unitary.
Diagrams without qubits give a scalar. All sites are the common site of the graph, in the order
of the inputs.

`to_graph()` builds the circuit with its scalar. `to_program(limits)` returns a gate program
and needs a space of dimension zero. Otherwise it returns ExpectedOrdinaryZx, since a program
has no positions. A program with a scalar other than one needs one of the
[phase-aware QASM writers](qasm.md#writers).

Phases outside multiples of 1/4 are emitted symbolically. The number of gates, CNOT gates, or
T gates is not minimal, and geometric cost is not considered.

## Limits and verification

`ExtractionOptions` has these defaults:

| Option | Default | Bounds |
| --- | --- | --- |
| `max_vertices` | 256 | Nodes of the input, including boundaries |
| `max_gates` | 10000 | Gates while they are collected, including H, CZ, and permutations |
| `max_work` | 10000000 | Edge changes, scans, and elimination |
| `verification` | Exact | Comparison of complete matrices with the default evaluation limits |

The first three return ExtractionLimit. `extract_program` has no vertex limit, and it returns
ProgramLimit and GraphLikeLimit for gates and work.

The `semantics` field records whether matrices were compared. Exact verification includes the
scalar, and only then is the output graph built. A diagram can need larger evaluation limits
after normalization than its source circuit. EvaluationLimit, UnsupportedPhase, and
ArithmeticOverflow are returned, and there is no silent retry without verification. The input
is never changed.

Powers of sqrt(2) are collected in the factor without expansion, so long circuits do not
overflow a coefficient.

`extract_certified` first searches for a focused XY gflow and returns NoGFlow if there is none.
The certificate describes the structure and does not replace the comparison of matrices.

## Validation

Tests extract every invertible 3 x 3 adjacency between outputs and inputs, permutations of the
boundary, Clifford+T circuits, Toffoli, explicit scalars, and closed spiders, and compare
complete matrices. Every smaller gate and work limit gives an error. Long CNOT circuits check
that the norm is kept without expansion. The
[Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md) proves single
steps of row addition and advance, but not the complete procedure.

```sh
cargo run --example extract_circuit
cargo run --release --example audit_circuits -- examples/data
```

The second example normalizes, reduces, and extracts all QASM files in the given files and
folders, and lists the stage and error code of each file. It does not compare matrices.
