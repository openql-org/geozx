<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Circuit construction

`geozx::circuit::Circuit::new(space, sites)` constructs an identity map with one
ordered qubit per supplied site. Empty circuits are scalar identity. Every site
must exist in the supplied space. Distinct qubits may occupy one site; coincident
coordinates do not identify distinct sites. Qubit zero is the most significant
boundary bit.

`append(gate)` applies a gate after the current circuit. Supported gates are H,
ZPhase, XPhase, and Cnot. ZPhase denotes diag(1, exp(i*pi*phase)); XPhase is H
ZPhase H, rather than a rotation with a discarded global phase. General rational
phases can be constructed; exact evaluation still requires Clifford+T phases.

CNOT uses a zero-phase Z control and X target, connected by a Plain edge, with
explicit scalar sqrt(2). This normalization gives the exact computational-basis
permutation, including reversed control order and spectator qubits.

Invalid indices or identical CNOT operands return InvalidQubit. CNOT operands
must occupy the same site; different site IDs return NonLocalEdge even when
coordinates coincide. No transport or routing is inserted implicitly. For remote
operations, use explicit `move_qubit` calls or construct transport graphs.

Append is transactional and retains the existing graph's complete site table.
It splices gate nodes into the selected output incidences; boundary IDs and
spectator wires remain unchanged. Single-qubit gates add one node and one edge;
CNOT adds two nodes and three edges, independent of spectator count. No rewrite
or gate cancellation is implicit. Evaluation has separate edge, intermediate-factor, coefficient,
and work limits; successful construction does not guarantee evaluability.
`graph()` borrows the graph; `into_graph()` transfers ownership for rewriting,
composition, adjoints, or geometric analysis.

## Explicit qubit transport

`move_qubit(qubit, destination)` appends one Transport edge for the selected
qubit by extending its output boundary; spectator wires are unchanged. The
destination must already exist in the circuit's complete site table. The circuit's input sites stay
fixed; `sites()` reports current output sites in qubit order. Subsequent gates
use those sites, so moving both CNOT operands to a common site permits the gate.
Returning a qubit to its original site requires another explicit move.

Every move is retained, including moves to the same site and between distinct
sites at equal coordinates. The tensor is identity and the transport cost is the
Euclidean distance, accumulated without implicit path shortening. Structural
site identity is independent of distance. No optimal routing is claimed.

Invalid qubits give InvalidQubit; unknown destinations give UnknownSite. Failed
moves leave both graph and current sites unchanged. Movement preserves existing
graph IDs and changes the old output node to an Identity, allocating one new
output node and one Transport edge. Qubit order and site IDs are preserved.
Graph evaluation and rewriting retain their existing resource bounds.

After `into_graph()`, explicit simplification can remove identity wiring and
shorten consecutive transport using the existing triangle certificate, while
preserving boundary sites and exact tensors. It cannot move transport past an
intervening quantum gate without a separate valid rewrite rule.

```sh
cargo run --example remote_cnot
```

## Construction invariants and complexity

Gate definitions and normalization are shared with extracted-circuit graph
construction. Circuit privately caches output incidences and exposes only an
immutable graph reference. Appending a gate checks its qubits, locality, scalar
arithmetic, and all required ID reservations before any edit; an error leaves
the graph and cache unchanged. The edit touches at most two wires and does not
clone or revalidate the complete graph. Movement uses the same preflight approach.

With the graph's BTreeMap storage, append performs a bounded number of O(log V)
and O(log E) lookups/insertions. Spectator qubits add no per-gate wiring. A graph
has q + h + 3c edges after initialization with q wires, h single-qubit gates,
and c CNOTs, before explicit movements or rewriting. Evaluation still has its
own contraction-width and work budgets; this size formula does not guarantee
that every circuit below the edge cap can be evaluated.

`Graph::validate()` builds degree counts in one pass over edges, including both
self-loop incidences, then checks node arities. Its graph-table work is
O((V+E) log V), rather than one complete edge scan per vertex. General `ports()`
queries still scan edges; there is no persistent incidence cache on arbitrary
mutable graphs.

```sh
cargo run --release --example construction_benchmark
```

The benchmark reports construction and repeated validation times as input size
grows. Timings are diagnostic and are not pass/fail performance assertions.
