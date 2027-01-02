<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-->

# Whole-diagram simplification

`simplify`, `phase_teleportation`, `interchange`, `rank_width`, and `generate` act on
complete diagrams and programs. Simplification, extraction, and exact values accept diagrams
on one site; a diagram with transports or several sites returns ExpectedOrdinaryZx. Use the
audited rewrites and [geometric strategies](geometric-strategies.md) when positions must be
retained. `interchange` and `rank_width` accept every placed diagram.

## Rules

A diagram is normalized once into Z spiders joined by simple normalized H edges, with
boundaries attached by plain or H edges. X spiders, H boxes, parallel edges, and
self-loops are converted with their scalars. Four levels are available.

| Level | Removes |
| --- | --- |
| Interior | Internal spiders with phase 1/2 or 3/2, adjacent internal Pauli pairs, and internal zero spiders of degree two |
| Clifford | Also internal Pauli spiders next to a boundary spider with a Pauli phase |
| Full | Also every remaining internal Pauli spider, by moving phases into gadgets; gadgets with equal support are fused |
| ThirdOrder | Also phases that vanish by [third-order identities](t-reduction.md); extraction can then fail |

After Full, no internal Clifford spider remains except the axels of phase gadgets.
Every rule keeps the exact scalar and holds for arbitrary values of the non-Clifford
phases. The number of non-Clifford phases never increases. The result has new node
and edge identifiers and no layout. Every boundary gets its own spider with a plain edge. A
spider keeps its first plain boundary, and each further one needs two more spiders with phase
zero. `max_steps` and `max_work` are inclusive; the
first returns a valid prefix with StepLimit, and the second returns GraphLikeLimit.

The default options select Full without a step limit, and compare complete matrices with the
default evaluation limits. Diagrams beyond these limits therefore need explicit limits or
`Verification::NotRequested`. The same holds for `teleport_phases` and `resynthesize`; their
results can be compared with `check_equivalence` instead.

Other defaults are:

| Options | Defaults |
| --- | --- |
| `SimplifyOptions`, `TeleportationOptions` | `max_work` 1000000000 |
| `DecompositionLimits` | `max_terms` 2^20, `max_work` 1000000000 |
| `InterchangeLimits` | `max_bytes` 16000000, `max_values` 2000000 |
| `RankAnnealingOptions` | 20000 iterations, seed 0, `max_work` 1000000000 |

## Phase teleportation

`teleport_phases` runs the Full level while recording which gates contribute, with
which sign, to every spider phase. Gates proved to act only through a signed sum are
merged into the first of them. All H and CNOT gates keep their order, so no extraction
is needed and CNOT counts cannot grow. Merging is exact for rational phases outside
the Clifford+T domain; only the optional matrix check needs that domain.

## Extraction

`extract_program` works from the outputs. It emits phases, CZ, and H from the frontier, pivots
a gadget axel with an adjacent frontier spider, and otherwise uses the row combination with
the fewest CNOT gates that gives a frontier spider one neighbor. It accepts simplified
circuits up to the Full level. A diagram for which no such row exists returns
ExtractionStalled. A closed spider becomes the scalar 1 + exp(i pi phase). The
[extraction contract](extraction.md) describes the procedure.

`resynthesize` combines simplification and extraction. Extraction
does not minimize gates and can increase CNOT counts, especially for circuits dominated by
multiplications in binary fields.

## Equivalence

`check_equivalence(a, b, max_work)` simplifies the adjoint of b after a.

- Equal: the programs are equal, including their global scalars.
- Proportional(c, f): a is the nonzero multiple c f of b.
- Different: no nonzero multiple of b equals a.
- Undecided: non-Clifford phases remain after the third-order search, b has a scalar outside
  sqrt(2)^k exp(i pi p), or the scalar of a is zero. This is not evidence of inequality.

If all remaining phases are Clifford, the remainder is extracted and its stabilizer
tableau is compared with the identity, so the first three answers are proofs. Width is
not limited by matrix size. Programs of different widths return BoundaryTypeMismatch, and an
exhausted `max_work` is an error, not an answer.

`check_diagram_equivalence(a, b, limits)` compares two diagrams on one site with equal numbers of
inputs and outputs. Qubits can be prepared and projected within them, so the maps need not be
unitary. With `<X, Y> = tr(X^dagger Y)`, all three values from closed diagrams:

- A = 0 exactly if `<A, A>` = 0. Two zero maps are Equal, and a zero map and another are Different.
- Otherwise A = s B for a number s exactly if `|<A, B>|^2 = <A, A> <B, B>`, by the equality case of
  the Cauchy-Schwarz inequality, and s = `<B, A> / <B, B>`.

The ratio s need not lie in Z[1/2, exp(i pi/4)]. Proportional holds a numerator in this ring, an
odd positive denominator in lowest terms, and a factor with the power of sqrt(2) and the phase.
Undecided means that phases remain in a trace that are not multiples of pi/4. The limits of
[exact values](#closed-diagrams-and-amplitudes) apply to each trace, and an exceeded limit is an
error.

## Closed diagrams and amplitudes

`evaluate_closed` and `amplitude` return exact values as sums of simplified diagrams.
With w = exp(i pi/4) and even weight |x|, a Pauli spider with n odd multiples of pi/4 as
neighbors uses

- n = 3, 4: w^|x| = i + (1-i) ([x=0] - i [x=1...1]), two terms;
- n = 5, 6: w^|x| = (-1+i)/2 + (-1-i)/2 i^|x| + 2 ([x=0] - i [x=1...1]), three terms.

The last bracket is absent for odd n. Each identity is checked by substituting the even
weights 0, 2, 4, 6. Without such a spider, a trivial parity gadget turns five phases into
one with three terms, a growth of 2^(0.397 t) for t phases. Fewer than five phases are
removed in pairs with two terms. `max_terms` bounds the diagrams in the sum and returns
EvaluationLimit. Phases outside multiples of pi/4 return UnsupportedPhase unless they
cancel.

## Interchange and drawing

`write_graph` and `read_graph` use a versioned JSON document: dimension, sites, nodes
(kind, site, optional phase and layout), edges, ordered inputs and outputs, scalar, and
global factor. Integers that can exceed binary64 precision and all phases are strings.
Coordinates round-trip exactly. Identifiers become positions, so removed identifiers
are not kept. Unknown, missing, or repeated members and string escapes return
InterchangeSyntax with a byte offset, and graph validation errors keep their own type.

`write_dot` and `write_svg` draw a graph. SVG uses stored layouts if every node has one,
and otherwise columns: first by distance from the inputs, then the parts that are not
connected to an input, and last the outputs. Drawings cannot be read back, and their positions
have no geometric meaning.

## Rank decompositions

`RankTree::width` is the largest cut rank over F_2 among the edges of a binary tree over
all nodes, counting parallel edges modulo two. `anneal_rank_width` exchanges disjoint
subtrees with a seeded random sequence and returns the best tree visited. Its width is
an exact upper bound on rank-width, not a proof of optimality. Accepting moves uses
f64 arithmetic; the reported widths do not.

## Random programs

`RandomProgram::generate` draws H, T, and CNOT gates with given probabilities from
SplitMix64. Equal parameters give equal programs. The generator is not cryptographic.

## Validation

Rules are compared with the defining sums of random open graphs and with contraction of
general diagrams. Extraction and teleportation are compared with complete matrices for
small programs. Diagrams with ancillas are compared with the products of two entries of their
complete matrices, and with known answers at 150 qubits. Rank-width searches reach the known values 1 for paths and complete
graphs, 2 for a long cycle, and k-1 for a k by k grid. The Lean workspace proves single steps
of the [extraction](extraction.md#validation), but nothing else in these modules.

```sh
cargo run --example diagram_workflow
cargo run --release --example audit_simplifier -- examples/data/remote.qasm
```
