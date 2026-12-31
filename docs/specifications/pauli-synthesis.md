<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Synthesis from Pauli rotations

`synthesize_pauli_rotations` rewrites a program as rotations about Pauli axes followed by
one Clifford operator, and synthesizes both with few CNOT gates. It is most useful for
programs with many Clifford gates between few non-Clifford phases.

## Model

For a signed Pauli product P and a phase t, let R(P, t) be the projector onto P = 1 plus
exp(i pi t) times the projector onto P = -1. ZPhase(t) on wire q is R(Z_q, t). For a Clifford
operator C, R(Z_q, t) C = C R(C^-1 Z_q C, t). Moving every phase that is not a multiple of
1/2 before all Clifford gates therefore gives

```text
U = scalar C R(P_m, t_m) ... R(P_1, t_1).
```

A Clifford gate g emitted at the inputs replaces each remaining P by g P g^-1 and C by
C g^-1. A negative axis uses R(-P, t) = exp(i pi t) R(P, -t).

## Search

Two rotations can be exchanged if their axes commute. Among the first `window` rotations,
those that commute with all earlier ones can be applied next. An axis on one wire is applied
as one phase. Otherwise a controlled Pauli gate, one CNOT up to gates on single wires,
shortens a shortest applicable axis. The choice maximizes the total change of axis lengths,
halved for each level of rotations that must be applied before, plus a small term for the
remaining Clifford operator.

The Clifford operator is reduced by the same gates until the images of X and Z of every
output wire lie on one wire. An odd number of wires anticommute in such a pair of images.
One gate turns two of them into commuting ones, and one gate clears a commuting wire, so
every step makes progress. Local gates, signs, and swaps finish the synthesis.

The result replaces the source only if it has fewer CNOT gates, or as many and fewer gates.
The search is greedy and not optimal. Rotations are neither merged nor split; apply
[phase teleportation](simplify.md) before and [local optimization](local-optimization.md)
after. Gate order and depth can change completely, and no coupling graph is considered.

## Exactness and limits

Rotations are exact by construction for every rational phase. The Clifford gates of the
source and of the result, without rotations, are compared exactly at every width. This
proves that they agree up to a scalar and gives that scalar, so the complete program is
equal including its global factor.

`max_work` counts visited axes. If it or `max_gates` is exhausted, the source is returned
and `complete` is false. The defaults are 2^30 for `max_work`, 64 rotations for `window`, and
the usual program limits.

## Measurements

Mean CNOT counts of five random circuits with 8 qubits and 800 gates, for the seeds 0 to 4 of
the example below. Each gate is a T gate with probability p, and otherwise S, a quarter turn
about X, or CNOT with equal probability. The example proves every result equal to its source.

| p | Local optimization | Teleportation, then this synthesis, then local optimization |
| --- | --- | --- |
| 0 | 242.4 | 35.8 |
| 0.03 | 236.8 | 78.8 |
| 0.06 | 230.8 | 111.0 |
| 0.09 | 220.2 | 140.8 |
| 0.15 | 209.6 | 177.2 |
| 0.3 | 174.2 | 174.2 |

```sh
cargo run --release --example near_clifford_counts
```

With many T gates the advantage disappears, and the source is often kept.

## Validation

Random programs with up to four wires are compared as complete matrices, exactly for multiples
of 1/4 and numerically for denominators of ten. Programs with 800 gates on eight wires are
proven equal by [diagram reduction](simplify.md). The
[Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md) proves the
normal form and the emission of gates, but not the search.

```sh
cargo run --example near_clifford
```
