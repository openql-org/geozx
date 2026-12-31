<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Axioms of complete ZX-calculi

`rewrite::axiom` contains the axioms of published complete calculi as exact, audited
replacements. A calculus is complete if two diagrams with equal matrices can always be
transformed into each other by its axioms.

[Completeness and minimality](zx-completeness.md) explains the theory, compares the names in
the papers, and separates checked statements from cited theorems. This document describes
the diagrams and the API.

| Ruleset | Axioms | Colors | Complete for | Source |
| --- | --- | --- | --- | --- |
| CliffordT | S1, S2, S3, E, B1, B2, K, SUP, EU, H, C, BW | both | multiples of pi/4 | [arXiv:1705.11151](https://arxiv.org/abs/1705.11151) |
| Minimal | S1, S2, E, B1, B2, EU, H, EU-ZXZ | as listed | real angles | [arXiv:2608.14872](https://arxiv.org/abs/2608.14872) |
| MinimalHadamard | S1, S2, B1, B2, H, EU-ZHZ, IV | as listed | real angles | [arXiv:2608.14872](https://arxiv.org/abs/2608.14872) |

The general reference for completeness is Q. Wang,
[Completeness of the ZX-calculus](https://arxiv.org/abs/2209.14894). Its calculi have two
additional generators, which are not node kinds here.

## Agreement of the languages

The generators and their matrices are those of the [reference semantics](semantics.md): Z
and X spiders of any arity, normalized H, wires, cups, and caps. `Cyclotomic8` represents
the ring Z[1/2, exp(i pi/4)] of all matrix entries of the fragment, within its integer
range. Three notations are additional:

- A Hadamard edge is a wire through an H node, and an Identity node is a wire.
  `expose_generators` removes both notations. It keeps an Identity node on a closed wire
  or next to a transport.
- A graph has an explicit scalar and factor. Axiom steps never change them, because every
  axiom balances its scalars by diagrams.
- Sites and transports are not part of the calculus. All nodes of one replacement lie at
  one site, and transport edges are left in place.

Only connectivity matters in a `Graph`, so bending, crossing, and turning diagrams upside
down need no steps.

## Axioms

Z(a) and X(a) are spiders with phase a, a dash is a wire, and s = X(0) - Z(0) is a closed
diagram with value sqrt(2).

| Axiom | Left side | Right side | Related local rule |
| --- | --- | --- | --- |
| S1 | Z(a) and Z(b) joined by at least one wire | Z(a+b) | ZFusion, XFusion: one wire |
| S2, S3 | Z(0) with two legs | a wire, straight or bent | Identity |
| E | Z(pi/4) - X(-pi/4) | the empty diagram | none |
| B1 | s, and X(0) - Z(0) with two legs | X(0) on each leg | none |
| B2 | s, and a square of two Z(0) and two X(0) | X(0) - Z(0) with two legs each | Bialgebra, with s as a scalar |
| K | s, and X(a) - Z(pi) on a wire | X(a) - Z(pi) closed, and Z(pi) - X(-a) on a wire | none |
| SUP | Z(a) and Z(a+pi) on X(0) | Z(2a+pi) joined twice to X(0) | none |
| EU | H | Z(pi/2) - X(0) - Z(pi/2) with Z(-pi/2) on X(0) | none |
| H | X(a) with H on every leg | Z(a) | none; graph-like normalization uses it |
| C | see below | the mirror image with c negated | none |
| BW | see below | see below | none |
| EU-ZXZ | Z(a1) - X(a2) - Z(a3) on a wire | X(b1) - Z(b2) - X(b3) on a wire, t, and X(pi) - Z(c) | none |
| EU-ZHZ | Z(a1) - H - Z(a2) on a wire | the same form | none |
| IV | t, and X(0) - Z(a) | the empty diagram | none |

Here t = X(0) - Z(0) joined by three wires has the value 1/sqrt(2), and X(pi) - Z(c) has
the value sqrt(2) exp(i c).

C has inputs 1, 2, 3 and one output. X(c) on wire 1 is joined to Z(0) on wire 2, which
ends in X(-c). That spider is joined to Z(a) on wire 1 and Z(b) on wire 3. Below them,
wire 1 has X(0) with a leaf Z(a), and wire 3 has X(pi) with a leaf Z(b). Both end in the
output spider Z(0). On the right side the spiders of c are on wire 3, a and b change
places, and c is negated.

In BW, let T(p) be Z(0) on the input, joined to X(p) with two leaves Z(pi/4), and followed
by X(p) with a leaf Z(pi/4). The left side is T(0), Z(-pi/2), and T(0) upside down. The
right side is T(pi), Z(pi/4), and X(pi/2).

The parameters of the first twelve axioms and of IV accept every rational phase. The
equations hold for arbitrary phases, but the completeness theorem of the Clifford+T set is
only for multiples of pi/4.

## Euler exchange

`Axiom::euler_zxz` and `Axiom::euler_zhz` compute the right side from the left side. With
p = (a1+a3)/2 and m = (a1-a3)/2, let

```text
z = cos(a2/2) cos p + i sin(a2/2) cos m
w = cos(a2/2) sin p - i sin(a2/2) sin m
b1 = arg z + arg w,  b3 = arg z - arg w,  b2 = 2 arg(|z| + i |w|)
c = p - arg z + (a2 - b2)/2
```

where the argument of zero is zero. For EU-ZHZ, p and m use the two given phases,
z = -sin p + i cos m, w = cos p - i sin m, and pi replaces a2 in c.

Phases in a `Graph` are rational multiples of pi, while b1, b2, b3, and c are often not.
The three phases pi/4 are an example. Such a call returns UnsupportedPhase; nothing is
rounded. Floating-point arithmetic only proposes a point of a grid that contains every
rational solution. `Axiom::equation` then decides the equation exactly, for all rational
phases and not only in the ring of `Cyclotomic8`, and returns SemanticMismatch for wrong
phases. The orders of the roots of unity are bounded and give EvaluationLimit beyond. The
theory document contains the [proofs](zx-completeness.md#4-the-euler-exchange).

An Euler exchange can leave a fragment: Z(0) - X(pi/4) - Z(0) becomes two phases pi/8.

## Steps and derivations

`AxiomStep` is an axiom with a direction and an optional exchange of colors. `Occurrence`
names the site, the replaced nodes, and the port of every leg. `find_occurrences` lists
occurrences; the order of legs at one spider can be changed by the caller to choose how a
spider splits, and the two ends of a wire can be exchanged. A match must account for every
incidence of the replaced nodes.

`apply` changes a copy, checks boundaries and transport terms, compares the exact matrices
unless verification is not requested, and then commits. A mismatch of the occurrence gives
StaleRewriteMatch. A new wire between two H edges keeps an Identity node, since cancelling
two H is a derived rule.

`Ruleset::contains` decides whether a step belongs to a set, and `Derivation::uses_only`
does so for all recorded steps. The minimal sets have no exchanged colors: a two-legged
X(0) is a derived identity there. They contain an Euler exchange only with the phases of
the formula, for some real angles that represent the given phases. The other solution of
the exchange is an exact equation, but not an axiom.

`Derivation` records steps from a starting diagram. `proves` repeats all steps and compares
the result with another diagram by `same_diagram`, an isomorphism test that keeps ordered
boundaries, phases, sites, edge kinds, and scalars. Replay needs no matrices, so it also
checks derivations of diagrams that are too large to evaluate. The searches have inclusive
work limits and return GraphLikeLimit.

`Lemma::new` turns a derivation and its end into a proved equation. `Step` is an axiom step or
a lemma in one direction, and both are found, applied, and recorded in the same way. The
constructor replays the derivation and compares diagrams; equal matrices do not suffice.
It returns InvalidGraphRewrite if the end is not reached, if a side has both nodes and a
bare wire, or if the diagrams have transport edges or several sites. Lemmas have no form
with exchanged colors, since the minimal sets do not contain it.

## Limits of the claims

- Completeness is a cited theorem for each set. There is no search that finds a derivation.
  Matrix comparison decides equality of small diagrams without one.
- The minimal sets are complete with real angles, while derivations here have rational
  phases only. No completeness is claimed for them, and the
  [theory document](zx-completeness.md#7-rational-phases) gives a true equation that the
  tested rational exchanges cannot prove.
- `simplify`, graph-like simplification, and `check_equivalence` use their own exact rules.
  They are not complete and do not produce derivations from these axioms.
- The angle labels of C and BW are small in the figure. Their readings were fixed by the
  condition that both sides are equal, together with the uses of C and the triangle notation
  in the paper.

## Validation

- Both sides of every axiom are compared exactly, in both colors, for all phases that are
  multiples of pi/4 and small arities. Selected sides are compared with closed forms.
- Every axiom is applied in both directions, alone and inside larger diagrams.
- Euler exchanges on a grid of phases are compared with an independent numerical criterion
  for rational solutions, and successful cases with complex matrices. A phase error of
  2 pi/10^8 is rejected.
- X(0) = wire is derived in both minimal sets, and each of their axioms is shown to be
  independent of the others on the tested instances.
- The Lean development covers fusion along one wire, identity, bialgebra, and color change,
  but not the other axioms or the theorems about completeness.

```sh
cargo run --example zx_axioms
```
