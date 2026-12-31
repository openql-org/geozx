<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Command-line guide

Build with `cargo build --release` and run `target/release/geozx --help`, or use
`cargo run -- <command>`.

```sh
cargo run -- inspect examples/data/remote.qasm
cargo run -- optimize examples/data/remote.qasm
cargo run -- extract examples/data/remote.qasm
cargo run -- route --coupling 0:1:1,1:2:1 examples/data/remote.qasm
cargo run -- matrix examples/data/remote.qasm
cargo run -- compare --with examples/data/remote.qasm examples/data/remote.qasm
cargo run -- amplitude --in 000 --out 000 examples/data/remote.qasm
cargo run -- graph --level full --format svg examples/data/remote.qasm
cargo run -- rank-width examples/data/remote.qasm
cargo run -- random --qubits 4 --gates 50 --seed 7
cargo run -- link --braid 1,1,1 --strands 2 --prime 2
```

The file `teleport.qasm` contains measurements and conditional gates:

```sh
cargo run -- inspect examples/data/teleport.qasm
cargo run -- compare --with examples/data/teleport.qasm examples/data/teleport.qasm
cargo run -- graph --format svg examples/data/teleport.qasm
```

## Input and output

A command reads one file, or standard input if the name is `-` or missing. `compare` also reads
the file in `--with`; only one of the two can be standard input. `random` and `link` read
nothing. Files are only read, never written. Results go to standard output.

| Input | Commands |
| --- | --- |
| [OpenQASM 2](specifications/qasm.md), unitary | All commands that read input |
| OpenQASM 2 with [measurement, reset, or conditions](specifications/classical-control.md) | `inspect`, `compare`, `graph`, `rank-width` |
| [Graph JSON](specifications/simplify.md#interchange-and-drawing) | `graph`, `rank-width` |

`optimize`, `extract`, and `route` write QASM to standard output and one JSON report to standard
error. `graph` writes a report only if it simplifies. All computation finishes before anything
is written, but an operating system error can still interrupt a stream.

A failure returns a nonzero exit code, writes one line with the error code to standard error,
and writes no result. Errors name a file that cannot be read, and syntax
errors the input, line, and column.

Integers that can exceed the precision of binary64 numbers are JSON strings.

## Commands

### inspect

Width, gates, CNOT gates, depth, non-Clifford phases, and the complete scalar. For circuits with
classical registers, it counts gates, measurements, resets, and conditional steps.

### optimize

Applies, in this order, [phase teleportation](specifications/simplify.md#phase-teleportation),
[local optimization](specifications/local-optimization.md),
[phase-block optimization](specifications/phase-gadgets.md), and local optimization again. A
[synthesis from Pauli rotations](specifications/pauli-synthesis.md) replaces the circuit
if it has fewer CNOT gates, or as many and fewer gates, followed by local optimization.
`--reduce-t` adds a
[third-order T search](specifications/t-reduction.md) after the first local optimization,
which can increase the number of CNOT gates.

### extract

Simplifies the diagram at `--level` (default `full`), extracts a circuit, and applies local
optimization. `third-order` often makes [extraction](specifications/extraction.md) stall. The
result can have more gates than the input.

### route

Maps the circuit to the couplings in `--coupling`, written as `A:B:COST` and separated by
commas. An empty string means no couplings. [Routing](specifications/routing.md) is weighted by
default, keeps placements between gates, and restores all wires at the end.

- `--directed` allows a CNOT only from A to B.
- `--hadamard-cost N` sets the cost of an H gate, by default 1.
- `--restore-each` restores the placement after every CNOT.
- `--blocks` synthesizes whole blocks of CNOT and phase gates. It ignores costs during the
  search and cannot be combined with the previous two options.

### matrix

The complete matrix in row-major order, with qubit 0 as the most significant bit. Exact entries
have four integer coefficients in the basis 1, w, w^2, w^3 with w = exp(i pi/4), and an exponent
of 1/2. `--approximate` gives real and imaginary parts as floating-point numbers without a
rigorous error bound.

### compare

Compares the input with the circuit in `--with`. The relation is `equal`, `proportional`,
`different`, or `undecided`. The last is not evidence of a difference. For `proportional`,
`first_over_second` is the exact multiple: the input equals it times the circuit in `--with`.
With classical registers, it compares the maps for all outcomes and answers `equal` or
`different`.

The exit code is zero for every relation, so a script must read `relation`. Circuits of
different widths are an error, not `different`.

### amplitude

One exact entry `<out| circuit |in>` for `--in` and `--out`, which list bits from qubit 0, and
the number of diagrams in the sum.

### graph

Writes the diagram as `json`, `dot`, or `svg`, selected by `--format`. The diagram is unchanged
unless `--level` is given. Results of simplification are not compared with matrices.

### rank-width

A rank decomposition as nested lists of node positions, its width, and the width of the balanced
starting tree. `--iterations` (default 20000) and `--seed` control the search.

### random

A reproducible circuit of H, T, and CNOT gates with `--qubits` wires. Options are `--gates`
(default 100), `--seed` (default 0), and the probabilities `--hadamard` and `--t` (default 0.2
each).

### link

Invariants of the closure of the braid `--braid` on `--strands` strands: components, writhe, the
Jones polynomial as pairs of an exponent of t^(1/2) and a coefficient, and
[Khovanov dimensions](specifications/topology.md#khovanov-homology) over F_p as triples of
homological degree, quantum degree, and dimension. `--prime` selects p, by default 2.

## Shared options

- `--level` is `none`, `interior`, `clifford`, `full`, or `third-order`, for `extract` and
  `graph`.
- `--ancillas N` adds N zero-state qubits after those of the circuit, and uses them or other idle
  qubits for gates with many controls. The width limit includes them. It applies to `inspect`,
  `optimize`, `extract`, `route`, and `matrix`, but not to circuits with classical registers.
- `--keep-global-phase` makes `optimize`, `extract`, and `route` write the global phase as gates.
  By default the QASM equals the input up to the global phase, and the report has
  `"global_phase":"omitted"`. The scalar in `after` always includes the phase. Keep the phase
  as gates if the circuit becomes a part of a controlled operation.
- `--no-verify` skips the [verification](#verification) of `optimize`, `extract`, and `route`.
  Other commands accept it without effect.

## Verification

Results of `optimize` and `extract`, with the scalar in `after`, are proved equal to the input.
The report names the method:

| `proof` | Method |
| --- | --- |
| `DiagramReduction` | The adjoint of the input after the result reduces to the identity. This also works for wide circuits |
| `CompleteMatrix` | Matrices were compared, because diagram reduction was undecided |
| `NotRequested` | `--no-verify` was given |

With `--reduce-t`, the blocks changed by the third-order search are compared as phase
polynomials, and the steps before and after it are proved as above. The report then has
`CompleteMatrix` if at least one of these proofs needed matrices.

`route` compares matrices and reports `verification_basis`. If routing changes a circuit that
is too wide or has unsupported phases, the command fails unless `--no-verify` is given. There
is no automatic change to approximate or unverified results.

## Costs in reports

`before` and `after` describe the compact program. `exported` describes the written QASM, which
can have more gates, since an X phase becomes three gates, and with `--keep-global-phase` the
global phase becomes gates too. For `route`, `native_cost` belongs to the written circuit and
`routed_native_cost` to the compact result. Phase gates have no cost in this model.

## Limits

All limits are inclusive, and zero is a real limit.

| Option | Default | Bounds |
| --- | --- | --- |
| `--max-qubits` | 64 | Width |
| `--max-gates` | 10000 | Gates read and written |
| `--max-work` | 10000000 | Each algorithm and evaluation separately, not the total time |
| `--max-vertices` | 4096 | Construction of diagrams |
| `--max-bytes` | 1000000 | Each input and the output |
| `--max-tokens` | 200000 | QASM tokens, or values in graph JSON |

Matrices have at most 4096 entries, so exact comparison and `matrix` work for up to six qubits.
A coupling list has at most 16384 entries.

## Use as a library

`cli::run` accepts arguments and streams, so that a Rust program can call the commands without a
process. See the [architecture](architecture.md#command-line).
