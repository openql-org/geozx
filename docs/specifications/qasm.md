<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# OpenQASM 2 interchange

`geozx::qasm` reads and writes a subset of OpenQASM 2 with exact angles and global phases. It is
not a complete implementation of OpenQASM 2, and OpenQASM 3 is not supported.

| Function | Result |
| --- | --- |
| `read_qasm2` | A [Program](phase-gadgets.md) of H, phase, and CNOT gates |
| `read_qasm2_with_ancillas` | The same, with zero-state wires added for gates with many controls |
| `read_qasm2_diagram` | A [Diagram](diagrams.md) |
| `write_qasm2` | Text, if the scalar is one |
| `write_qasm2_with_global_phase` | Text that writes a unit scalar as gates |
| `write_qasm2_without_global_phase` | Text that drops a unit scalar |

All readers share the lexer, the angle grammar, gate definitions, and the meaning of gate
names. Measurement, reset, and conditions have a
[separate reader and writer](classical-control.md#openqasm-2); the functions above reject them.

## Accepted language

- The header is `OPENQASM 2.0;`. The only accepted include is `"qelib1.inc"`. It enables the
  gate names below and is never read from a file.
- Several `qreg` declarations are allowed. They are joined in the order of declaration, and the
  first qubit is the most significant bit. Lengths are positive and names are unique.
- Names start with a lowercase ASCII letter and are not keywords.
- A register operand applies a gate elementwise. Registers in one statement need equal lengths,
  and single qubits are repeated.
- `gate` definitions may have angle parameters and use earlier gates. Bodies are checked when
  defined and expanded at each use. A name must be new. Nesting is limited to 256 levels.
- `barrier` is the identity and does not restrict later optimization.
- `//` and `/* */` comments are accepted. Comments and white space separate tokens, so
  `pi/1 6` and `p i` are errors.

Other includes, `opaque`, and unknown gate names return UnsupportedQasm.

### Angles

An angle is an expression of `+`, `-`, `*`, `/`, parentheses, integers, exact decimals, and
`pi`. In a gate body it can use the parameters. Its value must be zero or a rational multiple
of pi. `0.25*pi` and `- 3 * pi / 4` are accepted. `1.5`, `pi*pi`, `pi+1`, and functions such as
`sin` return UnsupportedQasm; nothing is rounded. An expression has at most 64 pairs of
parentheses. Angles that are not multiples of pi/4 stay
exact but are outside exact matrix evaluation.

### Gates

| Names | Meaning |
| --- | --- |
| `id`, `h`, `x`, `y`, `z`, `s`, `sdg`, `t`, `tdg`, `sx`, `sxdg` | Fixed gates. `sx` is H P(pi/2) H |
| `u1`, `p` | P(a) = diag(1, exp(i a)) |
| `rx`, `ry`, `rz` | exp(-i a Q/2) for Q = X, Y, Z |
| `u2`, `u3`, `U` | U3, where `u2` has theta = pi/2 |
| `cx`, `CX`, `cy`, `cz`, `ch`, `csx`, `swap` | Two-qubit gates. `csx` controls `sx` with its phase |
| `crx`, `cry`, `crz`, `cu1` | Controlled rotations and controlled P |
| `cu3`, `cu` | Controlled U3. The fourth parameter g of `cu` controls the phase exp(i g) |
| `rxx`, `rzz` | exp(-i a (Q tensor Q)/2) for Q = X, Z |
| `ccx`, `cswap` | Toffoli and Fredkin gates |
| `mcx`, `mcp` | X or P(a) on the last operand, controlled by all others, possibly none |

Only `U` and `CX` are available without the include. Some names are extensions that the
historical file `qelib1.inc` does not contain.

### Phase convention

OpenQASM 2 does not fix the global phase of its library gates. GeoZX uses the matrices of the
Qiskit gates with these names, also for the primitive `U`. See the
[IBM documentation of phase conventions](https://quantum.cloud.ibm.com/docs/en/api/qiskit/qasm2#openqasm-2-phase-conventions).
In particular `rz` is not `u1`, and `rz(2*pi)` is -I. There is no mode with other conventions.
Global phases are kept in the result and are never dropped by a reader.

## Results of the readers

`read_qasm2` lowers every gate to the compact gates of a Program and keeps the scalar and the
global factor. Its [lowering](phase-gadgets.md#general-unitary-lowering-and-global-phase) grows
exponentially with the number of controls. `read_qasm2_with_ancillas` avoids this with
additional wires after the qubits of the circuit, which must start in the zero state.

`read_qasm2_diagram` builds a diagram in a space of dimension zero and uses projected ancillas
for long control lists.

## Writers

Output uses one register `q`, the gates `h`, `cx`, and `u1`, and writes XPhase as H, `u1`, H.
Reading it back gives the same map, but not the original names, comments, or gates.

A gate list cannot hold an arbitrary scalar, so the writers differ:

- `write_qasm2` returns UnsupportedQasm unless the complete scalar is one.
- `write_qasm2_with_global_phase` accepts a scalar of norm one and places gates on the first
  qubit before the program. Multiples of pi/4 use only Clifford gates:

  ```text
  (P(pi/2), H) three times  = exp(i pi/4) I
  (P(a), X) twice           = exp(i a) I
  ```

  in application order. The first line, or its inverse, is used for odd multiples of pi/4. The
  second is used for the rest, and separately for a phase that is not a multiple of pi/4.
- `write_qasm2_without_global_phase` accepts the same scalars and writes only the gates. The
  result equals the program up to its global phase.

Scalars with another norm return UnsupportedQasm. So does a phase other than one for the second
writer if there are no qubits. The added gates count toward all limits and increase the cost of
the written circuit.

## Limits and errors

`QasmLimits` has these defaults:

| Limit | Default | Bounds |
| --- | --- | --- |
| `max_bytes` | 1000000 | Source and output |
| `max_tokens` | 200000 | Tokens, and separately calls while definitions are expanded |
| `program` | 64 qubits, 10000 gates | Registers, instructions after expansion of definitions, lowered gates, and written gates |

For `read_qasm2_diagram`, `max_gates` counts instructions, including `id`, and `DiagramLimits`
bounds the vertices of the result.

QasmLimit, ProgramLimit, and ConstructionLimit report exceeded limits. QasmSyntax has a byte
offset, and `Error::position` converts it to a line and column. A repeated operand returns
InvalidQubit. No partial program, diagram, or text is returned.

## Validation

Tests read the supplied Qiskit reference matrices as QASM text and compare them including the
global phase. They cover full rotation periods, controlled phases, truth tables of
multi-controlled gates, `U` and `CX` without the include, malformed input, and exact limits. All
eight roots of unity are written and compared as matrices. Round trips with other angles use
approximate evaluation, which is not a proof of equality.

```sh
cargo run --example import_qasm
cargo run --example optimize_qasm
```
