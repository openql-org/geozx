<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Measurement, reset, and classical control

`dynamic_program::DynamicProgram` holds unitary gates, measurements, resets, and steps that
run only if a classical register has a given value. `boolean_diagram::BooleanDiagram` holds
one ZX diagram whose phases depend on Boolean variables.

## Meaning

Every measurement and every reset, in program order, has one Boolean variable for its
outcome. The program is one linear map K_m for each assignment m of the variables: the
product of the gates that run and of the projectors |b><b| onto the outcomes. A reset with
outcome b applies |0><b|. Maps are not normalized, so that the squared norm of K_m on a unit
state is the probability of m, and the sum of K_m^dagger K_m is the identity.

A measurement or reset whose condition is false has outcome 0; K_m is zero if m says
otherwise. `final_bits` computes the classical registers for m, or None in this case.
Classical bits start as 0, and bit 0 of a register is the least significant bit of the value
in a condition. Outcomes are never sampled, and unrecorded outcomes are not summed.

## Phases with variables

`BooleanPhase` is a polynomial in the variables without squares, with coefficients modulo 2
in units of pi. This form is unique. A condition is a product of outcomes or of one minus
an outcome, so conditional gates give such phases. All conditional gates are exact:

- A phase gate multiplies its phase by the condition c.
- H is `exp(-i pi c/4) S^c H S^c H S^c`, which is the identity for c = 0.
- CNOT is a sign (-1)^(c x y) between two spiders, written with the parity of x and y.
- Unitary operations are lowered to these gates with their exact global phase.

`substitute(values)` returns the ordinary diagram for given values.

`to_graph(max_terms)` returns one ordinary diagram for all values. Each variable is an input
before the other inputs, and the basis states |0> and |1> select its value. A phase with a
product of k factors, including the spider, becomes phases on up to 2^k - 1 parities with
2^(k-1) times the denominator. The product of two factors with coefficient 1 is one edge.

`simplify` applies [diagram simplification](simplify.md) to that diagram, so every rewrite
holds for all values at once, and then turns the inputs back into variables. `equals`
decides whether two diagrams are the same map with the same scalar for all values: it
evaluates the squared norm of their difference exactly. Its cost is exponential in the
non-Clifford phases that remain, not in wires or variables. Phases that are not multiples
of 1/4 after simplification return UnsupportedPhase, and coefficients beyond the exact
domain return ArithmeticOverflow; neither is an answer about equality.

## OpenQASM 2

`read_qasm2_dynamic` accepts `creg`, `measure`, `reset`, and `if(register==value)` before a
gate, a measurement, or a reset, in addition to the [unitary subset](qasm.md). Registers of
equal length are measured elementwise. `write_qasm2_dynamic` names registers c0, c1, and so
on, and encodes global phases as gates, under the condition of the step. The unitary readers
still reject these statements.

## Limits

`max_qubits` bounds the qubits and, separately, the classical bits; `max_gates` bounds the
steps. `max_terms` bounds the terms of each product of conditions and all parities of one
conversion; an excess returns ConstructionLimit. A condition on n measured bits can need 2^n
terms. New nodes lie on one site.

The optimizer, router, and extractor accept unitary programs only. Probabilities, mixed
states, loops, and OpenQASM 3 are not included.

## Validation

Random programs are compared for every outcome with products of dense matrices of the steps
that run, before and after simplification. Teleportation is compared with one half of the
identity for each outcome, and parity checks on 48 wires are proven equal to another
circuit for all outcomes. These modules have no Lean proofs.

```sh
cargo run --example classical_control
```
