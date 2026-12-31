<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Pure stabilizer density states

`stabilizer::StabilizerState` represents a normalized rank-one density operator
using an independently implemented binary stabilizer/destabilizer tableau. It is
std-only and never allocates a dense state vector or unitary. Qubit labels follow
the rest of GeoZX; Pauli-product slices list qubits from zero upwards.

This is a separate semantic domain: density states identify kets differing by
global phase. It is not a phase-sensitive ket, scalar-weighted ZX map, general
mixed state, or unitary representation. Existing exact diagram/matrix equality
is not replaced by this simulation. `from_program` starts in |0> and rejects any
explicit Program scalar other than one, even a unit global phase, rather than
silently treating scalar-weighted maps as normalized states. Non-Clifford gates
return UnsupportedStabilizerOperation.

## Exact tableau algebra

For n qubits there are n stabilizer generators and n dual destabilizer rows.
Each internal row represents i^p X^x Z^z, with all X factors before all Z factors.
Row multiplication adds 2*(z dot x') to p modulo four before XORing x and z.
Anticommutation is the symplectic parity x dot z' XOR z dot x'. The public
SignedPauli export converts this convention to signed products of I/X/Y/Z;
the number of Y factors contributes its own power of i.

`zero(n, limits)` initializes stabilizers Z_i and destabilizers X_i. `apply`
supports H, CNOT, and Z/X phase gates whose reduced phase denominator divides two.
H swaps the local X/Z bits and contributes the sign of XZ anticommutation. S maps
X to Y and Y to -X. CNOT maps X_control to X_control*X_target and Z_target to
Z_control*Z_target. Other rational phases are rejected without approximation.
`apply_pauli` applies I, X, Y or Z at a selected qubit. Invalid operands and budget
failures do not modify the state.

The stabilizer/destabilizer method is described in
[Aaronson and Gottesman, Improved Simulation of Stabilizer Circuits](https://arxiv.org/abs/quant-ph/0406196).
The implementation uses the row convention above and direct Pauli algebra; no external
simulator or ZX engine implementation is used.

## Expectations, measurements and feedforward

`expectation(axes)` returns Positive, Negative or Zero, representing exact
expectation +1, -1 or 0. If a stabilizer anticommutes with the observable, its
expectation vanishes. Otherwise the dual rows identify the product of stabilizer
generators that fixes its sign. An identity observable has expectation +1.

`postselect(axes, outcome)` selects a measurement eigenspace and normalizes the
state. Outcome false means eigenvalue +1; true means -1. The report gives the
chosen outcome and exact probability Certain (one) or Half (one half). A zero
probability branch returns ImpossibleMeasurement without changing the state.
`postselect_z(q, outcome)` provides the computational-basis specialization while
retaining the measured qubit. For a random branch, an anticommuting generator is
replaced by the signed observable and the other rows are updated by Pauli products.

`apply_if(bit, gate)` performs feedforward using an already resolved classical
bit. It validates the gate for both bit values; a false bit performs no quantum
update and consumes no gate-update budget. No randomness is generated. These APIs
provide explicit conditional pure-state branches, not an unconditional measurement
channel, reset channel, shot sampler, classical-register machine, or noise model.
Summing unrecorded branches into a mixed state is outside this representation.

## Clifford unitary equality up to global phase

`equivalent_clifford_programs_up_to_global_phase(left, right, limits)` compares
whole Clifford unitaries, not only the resulting |0> states. It requires equal
qubit counts and unit-norm explicit scalars. Their norms are checked exactly;
unit scalars are normalized explicitly under this projective contract. Zero and
nonunitary scalars are rejected. Non-Clifford gates are also rejected.

The comparison checks the conjugated images of every X_i and Z_i, including their
signs, using both halves of the premeasurement tableau. Equal images imply equal
conjugation on the full Pauli basis; therefore the relative unitary commutes with
all matrices and is a scalar phase. This is distinct from density-state equality:
I and Z give the same |0> density state but different unitary actions. Tests compare
this API with exact dense matrix cross products without division.

## State equality and bounds

`equivalent` compares normalized density states, checking stabilizer generators
against the other state's exact expectations. Differing generator bases may
represent the same state. Different qubit counts return ShapeMismatch. Derived
PartialEq compares tableau storage and configured limits, not semantic equality.

StabilizerLimits defaults to 1024 qubits and 100000000 work units. The limits are
stored in each state. Bounds use checked conservative work estimates: 4*n*n for
initial tableau storage, 32*n for a gate/Pauli update, 16*n*n+16*n for a query or
selected measurement, and n times that query bound for state equality. Each public
operation has its own budget; from_program charges construction plus all gates
against one total budget. Equality also respects the other state's query budget.
Overflow and exhausted budgets return StabilizerLimit before state mutation.
Zero-qubit states and identity measurements work with a zero budget.

Storage is O(n^2), gate updates O(n), expectations and selected measurements
O(n^2), and state equality O(n^3). Width and work are separate constraints;
successful construction does not promise every equality query fits its budget.
The unitary-comparison preflight bound is 12*n*n plus (32*n+1) times the total
input gate count; construction, gate propagation and comparison share that budget.
Explicit scalar arithmetic additionally retains Cyclotomic8 checked errors.
Clifford unitary comparison uses O(n^2+n*g) work for g input gates and O(n^2+g)
space including normalized program copies. These are algorithmic bounds, not
comparative timing guarantees.

Tests compare all Pauli expectations of small Clifford states and sequential
selected measurement branches with exact dense computational-basis calculations,
check signed generators, Bell feedforward, both measurement outcomes, identity
observables, phase conventions, inclusive budgets and atomic failures. A GHZ
example verifies expectation and measurement queries on 1024 qubits without
exponential storage.

The [Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md) proves the
row updates, expectations, probabilities, the update after a measurement, and that equal
images of every X_i and Z_i imply equal unitaries up to a unit scalar. It does not cover the
storage of rows, budgets, or errors.

```sh
cargo run --example stabilizer
```
