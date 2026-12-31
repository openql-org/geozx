<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Local gate optimization

`optimization::optimize_local(&program, ProgramLimits)` reduces compact Programs
without constructing a graph or dense matrix. The result includes the Program,
before/after gate, CNOT and unit-duration ASAP depth costs, and counts of
cancellation pairs, phase merges and basis changes. Global coefficient and
GlobalFactor metadata are retained exactly, including zero and non-Clifford
scalar phases. Input Programs are immutable; errors expose no partial result.

The phase convention is Pz(a)=diag(1,exp(i*pi*a)) and Px(a)=H Pz(a) H.
The implemented full-map identities are HH=I, CX CX=I with identical directed
operands, Pz(a)Pz(b)=Pz(a+b), Px(a)Px(b)=Px(a+b), H Pz(a) H=Px(a),
and H Px(a) H=Pz(a). Zero phase is identity. These identities introduce no
scalar or projective equivalence. Exact phase addition is modulo two and uses
checked finite rational arithmetic; an unrepresentable sum returns
ArithmeticOverflow rather than an approximation.

A first pass uses per-wire stacks and passes only over gates on disjoint wires. A second
pass also moves gates through commuting gates. It moves every H to the end, which turns a
CNOT into a controlled Pauli gate with a Z or X leg on each wire and a phase into a Z or X
rotation. Two gates commute if their legs agree on every shared wire. Thus a Z phase
passes a CNOT control, an X phase passes a target, CNOTs with a common control or a common
target commute, and CZ gates written as H CNOT H commute with each other, with Z phases,
and with controls. Equal pairs cancel and phases add if no other leg lies between them on
any of their wires. H gates are then restored, never more than before. Both passes repeat
while the gate count decreases.

Gates that commute for other reasons, such as pairs with different legs on two shared
wires, are not detected. No device topology, noise model, or transport placement is
inferred. This pass works on unplaced Programs.

Every successful rewrite decreases gate count; CNOT count cannot increase.
Zero gates are discarded, cancellations remove two gates, same-axis merges
replace two by at most one, and basis changes replace three by one. These rules
supply the exact algebraic justification, including outside the Clifford+T phase
domain; the API does not claim to have run matrix verification. Small-circuit
regressions compare independent tensor-enumerated gate matrices in application
order. General optimality is not claimed.

Each round takes O(gates log gates + qubits) time and linear storage, and every round but the
last removes gates. Program validation and two depth schedules are linear. Limits are
inclusive and apply to input width and input gate count, even if the result would be empty.
There is no unbounded search. A 100000-gate cancellation test exercises the path without
exponential matrix allocation.

`optimization::circuit_cost` independently schedules gates in application order,
assigning a gate one plus the largest previous layer on its operand wires.
All gates have duration one; independent gates share layers. This is an abstract
dependency depth, not device execution latency. An empty Program has depth zero.
Phase-block optimization, `route`, and `route_weighted` do not invoke this pass; callers
combine them explicitly. [Block routing](routing.md#block-synthesis) applies it to its
candidates.

```sh
cargo run --example optimize_local
```
