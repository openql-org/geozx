<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Pauli webs

`pauli_web::PauliWebs` finds the Pauli stabilizers of a ZX diagram and its detecting regions,
and moves Pauli errors to the boundary. It never evaluates tensors.

## Definition

A web assigns a Pauli axis to both ends of every edge such that each node fixes its product
of axes up to a sign:

- X on a plain edge or Transport edge is X at the other end; a Hadamard edge exchanges X and Z.
- A Z spider has X or Y on all legs or on none. The number of legs with Z or Y is even, or
  odd if X or Y occurs and the phase is 1/2 or 3/2. With a phase that is not a multiple of
  1/2, only I and Z occur.
- An X spider has the same conditions with X and Z exchanged.
- An identity node connects its legs, and a Hadamard node also exchanges X and Z.

These conditions are linear over GF(2). `PauliWebs::new` returns a basis in two parts:

- `stabilizers`: webs that are independent on the boundary. For the map D of the diagram,
  each proves the exact equation `i^phase P_out D P_in = D`.
- `detecting_regions`: closed webs, which are trivial on the boundary. A region with phase 2
  proves D = -D, so D = 0.

If all phases are multiples of 1/2, the stabilizers are complete: there is one for each
boundary wire. D is then zero exactly if a region has phase 2 or a spider without legs has
phase 1. Other phases can satisfy equations that no web shows, for example after two T
phases that would fuse to S. Bases are not unique and not sorted by size.

## Errors

A `Port` names one end of an edge. An error there acts away from the node at that end, so
that at end 0 it acts from end 0 to end 1. Errors at one port act in the order of the list.
Only the sign of Y depends on the direction.

- `syndrome` lists the regions with an odd number of anticommuting errors. If it is not
  empty, the diagram with the errors is zero.
- `propagate` returns a boundary operator with
  `D with errors = i^phase P_out D P_in`, or None if no product of node stabilizers absorbs
  the errors. If all phases are multiples of 1/2, None means exactly that the syndrome is not
  empty. The result is one of several, which differ by stabilizers.

Measurement outcomes are part of the diagram as phases 0 or 1. No noise model, probabilities,
or decoder are included. Edge kind Transport carries axes unchanged.

## Limits

For E edges the system has 2E unknowns. `max_work` bounds the 64-bit words changed by
elimination in the constructor, and separately in each call of `propagate`; exceeding it
returns PauliFlowLimit. Unknown edges and ends return UnknownEdge.

## Validation

Random diagrams with both colors, parallel edges, self-loops, and Hadamard edges are compared
with exact matrices: every equation including its phase, the number of Pauli pairs that fix
the matrix, and diagrams with explicit nodes for the errors. Webs of a program agree with the
independent [stabilizer tableau](stabilizer.md). The
[Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md) proves that
webs give exact equations, that a violated region makes the diagram zero, and how errors move
to the boundary. It does not prove that the stabilizers are complete.

```sh
cargo run --example pauli_webs
```
