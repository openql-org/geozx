<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Gate programs and parity-phase optimization

Program is an unplaced list of H, ZPhase, XPhase and Cnot gates with an explicit Cyclotomic8
coefficient and GlobalFactor multiplier. It validates operand indices and limits, exposes
immutable gates, and constructs an ordinary R^0 Diagram through `to_diagram(limits)`. This
retains normalization powers separately, allowing the full default gate budget without
expanding huge coefficients. The explicit Cyclotomic8 multiplier is preserved. `to_graph()`
materializes that factor in bounded Cyclotomic8 arithmetic and may return ArithmeticOverflow
for a long valid program; use the Diagram API when materialization is unnecessary.
ProgramLimits defaults to 64 qubits and 10000 gates. It does not silently convert an existing
geometric graph. ExtractedCircuit::to_program requires R^0 and preserves the scalar; geometric
input gives ExpectedOrdinaryZx.

PhaseGadget applies exp(i*pi*phase*parity) on the XOR of a nonempty unique support
set. Its implementation computes parity with CNOTs into the first support wire,
applies ZPhase, and uncomputes. Zero phase emits no gates. All scalar conventions
are exact; this is not an RZ rotation with a discarded phase.

`optimize_phase_blocks` accumulates maximal CNOT/ZPhase blocks as a reversible
binary map A and a sum of parity phases. A CNOT XORs the control parity into the
target; ZPhase contributes its angle on the current target parity. Equal parities
are merged using exact rational-phase addition modulo two. The phase gadgets
are synthesized on input parities, followed by the CNOT map A obtained by
reversing elimination to the identity. H and XPhase are retained as barriers.

The defining relation is

```text
|x> -> exp(i*pi*sum_s alpha_s * parity_s(x)) |A*x>.
```

Each maximal phase block is accepted or retained independently. A rejected
expensive block does not discard improvements in another block. H and XPhase
barriers remain in their original order.

The result reports block ranges in the original program, decisions, applied
merged phase occurrences, explicit scalar, semantic verification, and T/CNOT
counts before and after. Block reports include candidate gate, CNOT and T counts.
The aggregate decision is Applied if the returned program differs from the input,
and KeptOriginal otherwise. T count counts phase gates with reduced denominator
four in the Clifford+T family; None indicates an unknown T cost outside that
family. Arbitrary global scalar cost is not counted as a T gate. Combining equal
Clifford+T parities cannot increase this T count, but CNOT/gate count can increase.

The default NonIncreasingCnot policy retains a block if CNOT count grows or there
is no strict T, CNOT, or total-gate improvement. Always accepts resynthesis within
the gate budget regardless of cost. TCountThenCnot compares T count, then CNOT
count, then gate count lexicographically; when T cost is unknown it compares only
CNOT and gate counts. This policy can deliberately trade more CNOTs for fewer T
gates. A retained block contributes zero applied merged phases.

Candidate construction reserves space for the unchanged suffix of the input.
If the candidate exceeds the remaining gate budget, its partial output is
discarded and that block is retained with CandidateGateLimit. Later blocks are
still processed. Candidate gate/CNOT counts are Option values: None indicates
that the candidate was not fully constructed, never a zero count. Aggregate
candidate CNOT/T counts are unavailable if any block candidate was truncated;
T counts can also be unknown because of the phase domain. The returned program
always obeys the gate limit. This is a deterministic forward policy, not a search
for the globally best allocation of the gate budget. Work-budget exhaustion,
invalid input, and arithmetic failures remain errors rather than cost rejections.
This function merges equal parities only. See [T reduction](t-reduction.md) for
third-order identities and [simplification](simplify.md) for phases that move through a
whole diagram. Globally optimal synthesis is not claimed.

Default verification compares exact full matrices, including scalar, for a changed program
under the normal evaluation limits. If the returned program is structurally identical to the
input, verification instead proves equality by that identity and does not construct graphs or
evaluate matrices. The report records verification_basis as Unchanged, ExactMatrix, or, if both
programs have the same symbolic global factor,
[ExactMatrixWithSharedFactor](#general-unitary-lowering-and-global-phase). All three give
semantics Exact. This permits an unchanged symbolic or large program to be retained even when
matrix evaluation is unavailable. Actual changes still propagate evaluation limits and
unsupported phases.

Explicit NotRequested skips graph materialization and matrix evaluation while
retaining structural and checked phase arithmetic. Both the verification basis
and semantics record NotRequested. This allows long symbolic blocks to be
processed even when a materialized Cyclotomic8 graph scalar would overflow.

Options bound input/output qubits and gates and charge binary tables, row updates
and scans against a default 10000000 work budget. Failures return ProgramLimit or
the underlying typed arithmetic/evaluation error. Input programs never change.
Gadget gate budgets and resynthesized CNOT counts are checked, including temporary
elimination storage. The selected acceptance policy controls which valid proposals are returned.

Tests compare gadget diagonals and optimized blocks against direct computational
basis permutation/phase definitions, verify independent matrix equality, preserve
barriers and global scalar, and cover symbolic angles and resource failures.

The separate [graph phase-gadget pass](graph-gadgets.md) recognizes equal-support
patterns directly in GraphLike diagrams, retains normalized-edge scalar factors,
and removes zero-sum pairs. It does not rely on Program construction history.

## Program algebra

`Gate::adjoint()` negates the exact ZPhase/XPhase angle modulo two and retains
self-adjoint H/CNOT. `Program::adjoint(limits)` reverses gate application order,
applies those adjoints and conjugates the complete scalar. It is an inverse only
when the complete map is unitary; an arbitrary scalar is conjugated, not inverted.

`a.compose(&b, limits)` applies b first, then a, requiring equal qubit widths
(BoundaryTypeMismatch otherwise). `a.tensor(&b, limits)` places a on the more
significant wires and shifts every b operand by a.qubits(). It preserves all wire
orders and multiplies the complete scalars. Zero-width programs represent scalars
and obey the same operations. No geometry is inferred from unplaced programs.

Width, combined gate count and checked scalar arithmetic are preflighted before allocating
output gates. Limits are inclusive. Exceeded structural limits give ProgramLimit; finite
coefficient failure gives ArithmeticOverflow. Sources are immutable. These transformations
take linear time in the input gate count and perform no matrix evaluation, simplification or
implicit numerical approximation. General rational phases remain symbolic. Tests compare
independent matrix adjoint/composition/Kronecker products, all gate operand offsets and scalar
norms. The [Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md)
proves these three operations for any width, the merging of equal parity phases in a block,
and the phases on parities that lower many controls without ancillas. It does not prove the
CNOT synthesis of a linear map, the acceptance policies, or the lowering with ancillas.

```sh
cargo run --example program_algebra
```

## General unitary lowering and global phase

Program::from_operations(qubits, operations, limits) lowers supported unitary
Diagram operations to compact gates with their full global factor. RZ/RX/RY,
Y, U3, controlled rotations/U, CZ/SWAP, RXX/RZZ, controlled SWAP and finite
many-control X/phase operations are supported. Preparation/projection are not
unitary Program operations and return UnsupportedProgramOperation. General
unitary decomposition is shared with Diagram; Diagram retains its optimized
CZ/SWAP construction and ancillary large-control strategy.

Program lowering uses no ancillary wires. For many controls it synthesizes signed
parity phases via the identity `product_j x_j = sum_nonempty_S
(-1)^(|S|-1)*XOR_S(x)/2^(n-1)`. A Gray code order needs 2^n - 2 CNOTs for n wires, so
CCZ takes six, like Toffoli. This is exponential in controls; gate/qubit
limits are checked throughout and oversized mask widths give ProgramLimit.

`Program::from_operations_with_ancillas(qubits, operations, ancillas, limits)` adds wires
after the operands. They must start in the zero state and return to it; operations cannot
name them. X with k >= 3 controls uses Toffoli gates: 2k-3 with k-2 ancillas, or 4(k-2) with
k-2 other idle wires in any state, and otherwise one free wire splits the gate. Controlled
pi phases reduce to X. Other phases with two or more controls store the product of the
controls in an ancilla. All phases are then multiples of pi/4 for X and Z. If no wire is
free, the parity form is used. Equivalence with a circuit without ancillas holds only on
the zero state of the added wires.

Zero controlled phase emits no gates after operand validation. Resulting phases
may be outside Clifford+T even for a classical many-control gate. Exact rational
phase truth tables remain applicable; dense Cyclotomic8 evaluation is a separate
restricted domain. The supplied independent gate matrices also validate lowering.

The complete global multiplier is scalar()*factor(); scalar_value() requests its
bounded Cyclotomic8 value. Adjoint conjugates both parts; composition/tensor,
phase-block optimization and routing retain both. A non-Clifford global phase
is not converted to a gate phase or silently discarded. Canonical rational-phase
addition remains finite and may overflow for sufficiently large common denominators.
Diagram's retained-phase-component construction remains a separate larger domain.

Changed programs with an identical nonzero GlobalFactor can be verified exactly
by comparing coefficient-bearing gate matrices and retaining that shared factor.
The report uses ExactMatrixWithSharedFactor. This proves complete map equality,
not projective equality: different factors are never cancelled. It allows a global
exp(-i*pi/8) from an RZ gate even though that scalar alone is outside Cyclotomic8.
Relative gate phases outside the exact domain still give UnsupportedPhase.
