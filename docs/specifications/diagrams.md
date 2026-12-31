<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# General gate-to-diagram construction

`diagram::DiagramBuilder` translates operations into independently implemented ZX
syntax and an exact factored global multiplier. It does not depend on another
ZX engine. The smaller [`Circuit` API](circuits.md) shares the planning of primitive
gates, including the CNOT normalization.

## Exact angles, factors, and evaluation domains

RationalAngle is an **unwrapped rational multiple of pi**. Unlike RationalPhase,
it is not reduced modulo two. Its checked addition, halving, and negation preserve
rotation periods: RZ(2*pi) is -I, whereas a ZPhase of 2*pi is I. Integers use i128
and invalid denominators/range failures remain typed errors.

A Diagram represents

```text
sqrt(2)^factor.sqrt2_power * exp(i*pi*factor.phase) * tensor(unscaled_graph).
```

GlobalFactor keeps the exponent as i128 and the phase as a canonical RationalPhase.
It never expands large powers during construction. For example, RZ(pi/3) retains
phase -1/6 exactly even though this root is outside Cyclotomic8. The unscaled
graph's own Cyclotomic8 scalar remains part of its tensor semantics.

When adding a rotation's global phase would overflow the common i128 rational
representation, the builder retains that phase as a closed ZX scalar component
instead. It uses a zero-phase Z spider with a normalized H self-loop, joined by
another normalized H edge to a Z spider carrying the phase. Its tensor is exactly

```text
sum_{a,b in {0,1}} (-1)^(a+a*b) * exp(i*pi*phase*b) / 2
  = exp(i*pi*phase).
```

Thus unrelated denominators need not be combined to construct a long circuit.
Each retained term adds two vertices and two edges, with no extra normalization
power, and stays at the operation's site. It counts against the vertex budget;
a failed addition leaves the builder unchanged. The complete phase is represented
by the graph together with the stored GlobalFactor, never by factor() alone.
No floating-point approximation or arbitrary-precision dependency is introduced.
Individual angles and standalone GlobalFactor multiplication retain their
checked finite-rational limits. Construction does not remove evaluation budgets
or extend the exact Clifford+T evaluator to arbitrary roots of unity.

`unscaled_graph()` is deliberately named: using it without `factor()` changes the
map. `into_parts()` transfers both together. `to_graph()` explicitly attempts to
materialize the factor in Cyclotomic8, returning UnsupportedPhase or
ArithmeticOverflow when it cannot. `evaluate()` uses that bounded exact domain;
it never substitutes a floating-point answer.

`evaluate_complex()` is an explicitly approximate f64 complex evaluation. It
uses the same bounded contraction algorithm in a separate coefficient domain,
includes the global multiplier, and rejects nonfinite/unsupported numeric range
with NumericalOverflow. Cyclotomic coefficient conversion preserves integer
combinations before rounding. For opposite-sign terms it always rationalizes
using an exact checked integer numerator when that arithmetic fits, avoiding
both moderate and severe cancellation. If rationalization exceeds the integer
range, direct conversion is used only when the terms are not nearly equal;
otherwise it returns NumericalPrecisionLoss; nonzero components lost to scaling underflow return
NumericalOverflow. This detects selected conversion failures, not all numerical
instability during contraction. It is useful for arbitrary-angle matrix checks but is
not an exact equality certificate and carries no rigorous numerical error bound.
Contraction width, output entry, edge, and work budgets apply independently of
construction limits. Successful construction does not guarantee evaluability.

## Gate definitions

All arguments below are multiples of pi, and qubit zero is the most significant
input bit. Operations are appended in application order.

- CZ applies a minus sign only on |11>. It inserts two zero-phase Z spiders
  joined by one normalized Hadamard edge and retains the compensating sqrt(2).
- SWAP exchanges the designated bits by permuting live wire records. It creates
  no nodes or edges and changes no scalar; subsequent operations and projection
  use the permuted wires. Logical qubit IDs and final boundary order remain
  explicit. Both CZ and SWAP require distinct active wires at one common site.
- RX(a), RY(a), RZ(a) are exp(-i*pi*a*P/2), with P=X,Y,Z respectively. Their
  global factors are preserved, including for negative and full-turn angles.
- U3(t,p,l) = P(p) RY(t) P(l), with P(a)=diag(1,exp(i*pi*a)). Thus its matrix is
  `[[cos(pi*t/2), -exp(i*pi*l)*sin(pi*t/2)],
    [exp(i*pi*p)*sin(pi*t/2), exp(i*pi*(p+l))*cos(pi*t/2)]]`.
- CRX, CRY, CRZ act as identity for control zero and the specified rotation for
  control one. ControlledU similarly controls exp(i*pi*gamma)*U3; gamma is a
  controlled phase, never a discarded global phase of the whole diagram.
- RXX(a), RZZ(a) are exp(-i*pi*a*(X tensor X)/2) and
  exp(-i*pi*a*(Z tensor Z)/2).
- ControlledSwap exchanges a,b only when its distinct control bit is one.
- ControlledX and ControlledPhase accept any finite list of distinct controls,
  excluding the target. They activate only when all controls are one.
  ControlledPhase then applies P(a) on the target. With no controls they reduce
  to X and P(a). Invalid/duplicate/retired IDs return InvalidQubit.

The conventions agree with the defining matrices in the public IBM documentation
for [RZ](https://quantum.cloud.ibm.com/docs/en/api/qiskit/qiskit.circuit.library.RZGate),
[U](https://quantum.cloud.ibm.com/docs/en/api/qiskit/qiskit.circuit.library.UGate),
and [controlled U](https://quantum.cloud.ibm.com/docs/en/api/qiskit/qiskit.circuit.library.CUGate).
The core uses most-significant-first boundary ordering rather than Qiskit's
native little-endian wire indexing; the supplied reference fixtures account for that
ordering. The [OpenQASM readers](qasm.md#phase-convention) use these matrices for the
gate names of Qiskit, including U and u3.

## Decomposition identities

RX(a) is XPhase(a) with phase factor exp(-i*pi*a/2); RZ uses the same factor with
ZPhase. RY is P(1/2) RX(a) P(-1/2). RZZ is CNOT, RZ on the target, CNOT; RXX is
conjugated by H on both wires. A controlled phase uses half phases on control and
target plus CNOT, negative target half phase, CNOT.

Controlled U uses the ABC construction. In ordinary radian notation,
A=RZ(phi) RY(theta/2), B=RY(-theta/2) RZ(-(phi+lambda)/2),
C=RZ((lambda-phi)/2). Then ABC=I and AXBXC is RZ(phi) RY(theta) RZ(lambda).
An additional control phase (phi+lambda)/2+gamma produces the specified CU
matrix. Internal single-qubit rotation phases are accumulated exactly.

Toffoli is synthesized from H, CNOT, T and T-adjoint. Larger control lists use a
linear-size clean-ancilla AND ladder, followed by complete uncomputation and
zero projection. MCX uses no ancilla for up to two controls; MCP uses no ancilla
for up to one control. With two or more controls, MCP by an odd multiple of pi is
built as H-MCX-H on the target, so CCZ also needs no ancilla. For larger lists the
ancillas are explicit internal graph structure and count toward the vertex limit.

A projected ancilla is exact as a linear map but can remove the flow needed by
[frontier extraction](extraction.md), which then returns ExtractionStalled. To
extract such gates, use the ancilla-free lowering
`Program::from_operations(...)?.to_diagram(...)`. Its gate count grows exponentially
with the number of controls, and its smaller phases (pi/8 for three-controlled X)
are outside exact Cyclotomic8 evaluation; the ladder therefore remains the default.
Negative controls can be expressed
with explicit X gates before and after the controlled operation.

## Preparation, projection, geometry, and wire IDs

`prepare_zero(site)` appends a normalized |0> output and returns its fresh stable wire ID.
`project_zero(qubit)` applies the linear effect <0| and retires that wire without
renormalizing the remaining state. These are rectangular linear maps, not measurement channels
or automatic state renormalization. Each uses a degree-one zero-phase X spider and exact
factor 1/sqrt(2). Preparing then projecting zero gives scalar one; projecting a prepared one
gives scalar zero.

Wire IDs remain stable after projection and are not reused. `qubits()` counts
active outputs; it is not an upper bound on the numerical IDs. A later preparation
can return an ID larger than that count. `output_qubits()` lists the IDs in final
matrix row-bit order, sorted in creation order. Input columns retain the original
constructor order; prepared ancillas do not add external inputs.

Sites are explicit, including their identity when coordinates coincide. Entangling
operations require one common site and return NonLocalEdge otherwise. There is no
implicit routing or forgetting of geometry. Preparation requires an existing site.

## Atomic construction and limits

DiagramLimits defaults to 2000000 vertices, including initial boundaries, all
intermediate gates, and cleaned ancillas. Initial allocation is checked before
building identity wires; each planned vertex is checked against the current
count. Limit violations return ConstructionLimit without changing the builder.

Each operation creates a local patch of new nodes/edges, touched edge/node
records, and wire updates. All angle, factor, ID, locality, and vertex checks
finish before that patch is committed. No completed prefix of a failed operation
is retained. Existing graph prefixes are not cloned or revalidated per gate.
The graph's output list is materialized once at finish; stable-ID maps avoid
shifting all remaining wires after a projection.

With BTreeMap storage, construction performs O(log V + log E + log q) work per
emitted primitive, plus the input-sized decomposition work. Many-control gates
emit O(k) primitives for k controls, with bounded-size Toffoli decompositions.
Finishing costs O(q). These are structural complexity bounds, not real-time
promises or claims that gate/vertex counts are minimal.

Tests construct 100000 CNOTs with 200004 vertices and a factor exponent of 100000,
without materializing sqrt(2)^100000. Supplied Qiskit-generated fixture matrices
include global phase; further tests use direct basis definitions for zero and
four controls, clean ancillas, preparation/projection, rotation periods, exact
limits, geometric locality, and atomic failure paths.

The [Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md) proves the
matrices of RZ, RX, and U3 with their global phases, the controlled phase, CZ, RZZ, and
controlled U3 constructions, the closed phase component, and the zero preparation. It does not
prove the ancilla ladder or controlled SWAP.

```sh
cargo run --release --example large_diagram
```

This example reports construction times for up to 100000 gates.
