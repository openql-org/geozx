<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Completeness and minimality of the axioms

This document gives the theory behind `rewrite::axiom`: what the published theorems say,
how the axioms in GeoZX correspond to them, and which parts are checked here. The
[axiom contract](zx-axioms.md) describes the API.

Three kinds of statements are kept apart:

- **Checked**: a test decides it, for all listed instances or by an exact replay.
- **Derived**: a short argument is given in this document.
- **Cited**: a theorem of a paper, not proved or checked here.

## 1. Language and interpretation

A ZX-diagram with n inputs and m outputs is built from Z spiders, X spiders, H, and wires,
by placing diagrams side by side and by joining outputs to inputs. Its standard
interpretation is a matrix with 2^m rows and 2^n columns:

```text
[[Z(a), n to m]] = |0..0><0..0| + exp(i a) |1..1><1..1|
[[X(a), n to m]] = H^m [[Z(a), n to m]] H^n
[[H]]            = (1/sqrt(2)) [[1, 1], [1, -1]]
```

Side by side gives the tensor product, joining gives the matrix product. All papers below
use this interpretation, without a free scalar factor, and it is the one of the
[reference semantics](semantics.md).

Only connectivity matters: a diagram is an open graph, and bending or crossing wires is not
a step. A `Graph` stores exactly the connectivity, so this rule is built in. A second fact
is built in too: a `RationalPhase` is reduced modulo 2 pi, so that Z(a) and Z(a + 2 pi) are
the same diagram. In the papers this is a consequence of the axioms.

For a set A of equations, write A |- D = E if D becomes E by finitely many replacements of
one side of an equation by the other inside a larger diagram.

| Property | Meaning |
| --- | --- |
| Soundness | A \|- D = E implies [[D]] = [[E]] |
| Completeness | [[D]] = [[E]] implies A \|- D = E |
| Minimality | for each R in A, not (A without R) \|- R |
| Universality | every matrix over the coefficients is the interpretation of a diagram |

Soundness needs only that both sides of each axiom have equal matrices, since the
interpretation respects both compositions. Completeness and minimality are statements about
all derivations.

## 2. Published results

| Set | Fragment | Result | Source |
| --- | --- | --- | --- |
| ZX_full | all angles, with triangle and lambda box | complete | [W], Theorem 3.4.2 |
| ZX_C+T | multiples of pi/4, with triangle and lambda box | complete | [W], Theorem 4.3.2 |
| Twelve axioms | multiples of pi/4 | complete | [JPV], Theorem 1 |
| ZX_V | all angles | complete | [V], Theorem 1 |
| ZX'_V | all angles | complete | [V], Theorem 2 |
| ZX_opt = ZX_V without I_r | all angles | complete and minimal | [SV], Theorem 2.5 |
| ZX'_opt = ZX'_V without I_r | all angles | complete and minimal | [SV], Section 5 |

I_r is the red identity, X(0) with two legs = wire.

### How completeness is proved

Two methods occur in these papers.

**Translation.** The ZW-calculus has a normal form for every matrix over its coefficient
ring and is complete. Let XW and WX be translations between the calculi that keep the
interpretation. Completeness of a ZX set A follows from

1. if ZW |- P = Q then A |- WX(P) = WX(Q), which needs a check only for the ZW rules, and
2. A |- WX(XW(D)) = D, which needs a check only for the generators.

Indeed [[D]] = [[E]] gives [[XW(D)]] = [[XW(E)]], then ZW |- XW(D) = XW(E) by completeness of
ZW, then A |- WX(XW(D)) = WX(XW(E)) by 1, and A |- D = E by 2. This is the proof in [W] for
all pure qubit diagrams, Theorem 3.4.2, over the complex numbers, and Theorem 4.3.2 over
Z[1/2, exp(i pi/4)]. The proof in [JPV] is of the same kind; its encoding writes a complex
entry as a 4 x 4 matrix over the dyadic numbers, so 2 is slightly different.

**Derivation of a complete set.** If A |- R for every R in a complete set B, then A is
complete. Theorem 1 of [V] derives an earlier complete set, with K, SUP, C, BW, and a
trigonometric rule, from eight axioms and the two identities. Theorem 2.4 of [SV] derives
I_r from the others, and so the smaller sets are complete.

```mermaid
flowchart LR
  ZW[ZW normal forms] --> W[Wang: ZX_full and ZX_C+T]
  ZW --> J[JPV: twelve axioms, multiples of pi/4]
  G[Earlier complete set, all angles] --> V[Vilmart: ZX_V and ZX'_V]
  V --> S[Stoltz and Vilmart: ZX_opt and ZX'_opt]
  R[Derivation of I_r, replayed here] --> S
```

The arrows show the use of results in proofs. Everything except the last derivation is
cited.

## 3. Components of the axiom sets

The table lists all names. The columns [JPV], [V], and [SV] are the names in the figures.
[W] is Figure 5.1 and Figures 3.4 and 4.1, where some scalars are absent or placed
differently.

| GeoZX | [JPV] | [V], [SV] | [W] | Role |
| --- | --- | --- | --- | --- |
| S1 | S1 | S | S1 | Spiders of one color fuse: a commutative Frobenius algebra with phases |
| S2, S3 | S2, S3 | I_g | S2, S3 | The unit law: a phase-free spider with two legs is a wire |
| B1 | B1 | CP | B1 | Z copies the basis state of X |
| B2 | B2 | B | B2 | Bialgebra: Z and X are strongly complementary |
| H | H | H | H | H exchanges the colors |
| EU | EU | HD | EU | H as three rotations by pi/2 |
| E | E | E | (IV' is related) | A scalar with value one is empty |
| K | K | derivable | K2 | Pi commutation |
| SUP | SUP | derivable | absent | Supplementarity |
| C, BW | C, BW | derivable | absent | Needed for Clifford+T in [JPV] |
| EU-ZXZ | absent | EU | P | Exchange of the two Euler forms |
| EU-ZHZ | absent | EU' | absent | Euler form of Z(a1), H, Z(a2) |
| IV | absent | IV | (Lemma 4.1.1 is related) | Inverse of a scalar with any phase |

"Derivable" is Theorem 1 of [V]. The colors in S, I_g, CP, and B are fixed in the minimal
sets. The [JPV] set and [W] allow both.

Soundness is **checked**: `Axiom::equation` gives both sides, and tests compare their exact
matrices in both colors for all phases in multiples of pi/4 and small numbers of legs. The
Euler axioms are decided for each rational instance as described next.

[W] has two more generators, the triangle [[1, 1], [0, 1]] and the box diag(1, l) with l >= 0.
A diagram of spiders with the matrix of the triangle is given there in equation (3.23), and
a test **checks** it exactly. The rules of Figures 3.2, 3.3, 3.5, and 4.2 for these
generators are not steps in GeoZX, and no theorem about ZX_full or ZX_C+T applies to the
steps directly. [W] is the reference for the fact that pure qubit diagrams have a complete
calculus and for the closed formula of the Euler exchange.

## 4. The Euler exchange

### Formula

Let M be the matrix of Z(a1), X(a2), Z(a3) in order of application, and

```text
p = (a1 + a3)/2,  m = (a1 - a3)/2
z = cos(a2/2) cos p + i sin(a2/2) cos m
w = cos(a2/2) sin p - i sin(a2/2) sin m
```

Direct multiplication gives, with z* the complex conjugate,

```text
H M H = exp(i (a2/2 + p)) [[  z*, -i w ],
                           [ -i w*,  z ]].
```

The right side exp(i c) X(b3) Z(b2) X(b1) becomes, after the same conjugation,

```text
exp(i (c + b2/2)) [[ cos(b2/2),            -i sin(b2/2) exp(i b1)    ],
                   [ -i sin(b2/2) exp(i b3), cos(b2/2) exp(i (b1+b3)) ]].
```

Comparison of the entries gives the conditions

```text
tan(b2/2) = |w| / |z|,  b1 + b3 = 2 arg z,  b1 - b3 = 2 arg w,  c = p - arg z + (a2 - b2)/2,
```

which b1 = arg z + arg w and b3 = arg z - arg w satisfy. This is Corollary 5.3.2 of [W],
with the phase c of [V]. For Z(a1), H, Z(a2) the same calculation has p = (a1+a2)/2,
m = (a1-a2)/2, z = -sin p + i cos m, w = cos p - i sin m, and pi in place of a2 in c.

If z = 0 or w = 0, one of the two conditions on b1 and b3 is empty, and the papers choose
arg 0 = 0. This choice depends on the real angles and not only on their classes modulo
2 pi: for EU-ZHZ the angles pi/2, -pi/2 give the outer phases -pi/4 and pi/4, while pi/2,
3 pi/2 give 3 pi/4 and -3 pi/4. Both are instances of the axiom, and
`Ruleset::contains` accepts both. If z and w are not zero, a change by 2 pi negates both,
and the result is the same.

### Rational solutions

Let all given phases be rational multiples of pi, and N a multiple of eight such that
exp(i a1), exp(i a2), exp(i a3) are N-th roots of unity. Let F be the field generated by the
N-th roots of unity. It contains sqrt(2), so all entries of H M H are in F.

- exp(i (b1+b3)) and exp(i (b1-b3)) are quotients of entries, so they are in F. Hence the
  squares of exp(i b1) and exp(i b3) are in F.
- tan^2(b2/2) = |w|^2/|z|^2 is in F, so cos b2 is in F, and exp(i b2) is a root of a
  quadratic polynomial over F.

If b1 is rational, exp(i b1) is a root of unity with its square in F, so its order divides
2N. If b2 is rational and exp(i b2) has order k, the field of roots of unity of order
lcm(k, N) has degree at most two over F. Euler's function then allows only orders
dividing 2N or 3N. Finally exp(i c) is a quotient of an entry of H M H by an entry of the
other matrix. So all rational right sides are multiples of 2 pi/(6N). The solver rounds the
floating-point values of the formula to this grid, and the exact test below accepts or
rejects the result. Rounding never decides an equation.

Often there is no rational solution. For three phases pi/4 one gets
|z|^2 = (1 + sin^2(pi/8))/2 and cos b2 = 2 |z|^2 - 1 = (2 - sqrt(2))/4. For a rational
multiple of pi, 2 cos b2 is an algebraic integer; here it is 1 - sqrt(2)/2, whose norm 1/2
is not an integer.

### Exact test

Every entry of the two matrices, multiplied by four, is a sum of integer multiples of n-th
roots of unity, P(r) with P an integer polynomial and r = exp(2 pi i/n). Let

```text
Q(x) = product over primes q dividing n of (1 - x^(n/q)).
```

An n-th root of unity s satisfies Q(s) = 0 exactly if s^(n/q) = 1 for some q, that is, if s
is not primitive. If P(r) = 0, then P vanishes at all primitive n-th roots, because they
are conjugate over the rational numbers. So P Q vanishes at all n-th roots of unity, and
x^n - 1 divides P Q. Conversely, if x^n - 1 divides P Q, then P(r) Q(r) = 0 with Q(r) not
zero, so P(r) = 0. The test therefore reduces P Q modulo x^n - 1 with integers and checks
that every coefficient is zero.

## 5. Completeness of the minimal sets

Theorems 1 and 2 of [V] are cited. What remains is A |- X(0) = wire for each minimal set A.
This is **checked**: a test lists the diagrams of a derivation, finds each replacement, and
replays all steps. No matrix is used to accept a step. The intermediate equations are
`Lemma` values, and `Derivation::uses_only` confirms that all steps, also inside lemmas,
belong to the set.

In the following, s = X(0) - Z(0), t is the same pair joined by three wires, and
p = X(pi) - Z(0). Their values are sqrt(2), 1/sqrt(2), and sqrt(2).

### ZX_opt

The derivation follows Appendix A of [SV]. A chain is written from input to output.

| Lemma | Equation | Used axioms and lemmas |
| --- | --- | --- |
| H0 | H, X(0), H = wire | H, S2 |
| HC | X(0), H = H, X(0) | H0 |
| LI | t p X(0) = wire | H0, HC, S2, EU-ZXZ for three phases zero |
| LS | t p X(a) - X(b) = X(a+b) | H0, LI, H, S1 |
| HF | s s and X(0), Z(0) joined twice = the two spiders apart | LI, LS, S1, S2, B2, B1 |
| IV0 | s t = empty | E, LS, B1, HF, LI, S1, S2 |
| IV1 | t p t p = empty | E, S1, LI, LS, B1, B2 |
| D | Z(-pi/2) on the state X(0) can be removed | H0, EU, IV1, S1, S2, LS, LI, H |
| D' | X(0) - Z(pi) = s | D, S1 |
| I_r | X(0) = wire | LI, H, D', IV0 |

The last step reads: a wire is t p X(0) by LI. Two uses of H turn p into X(0) - Z(pi), which
is s by D', and s t is empty by IV0.

### ZX'_opt

This derivation uses the lemmas H0, HC, RT, and ZC of Appendix C of [SV], and then a
shorter path. Let c be X(0) on a wire.

| Lemma | Equation | Used axioms and lemmas |
| --- | --- | --- |
| HX | X(a) = Z(a) with H and X(0) on every leg | H0, H, HC |
| RT | two copies of c with leaves X(0) = c c | S2, S1, B1, HX, H0, HC, B2, H |
| Four | c c c c = c c | RT, S2, S1, B1, B2 |
| Inverse | c H H = wire | HC, H0 |
| Two | c c = wire | Inverse, Four |
| ZC | Z(a), H, H = H, H, Z(a) for a = pi/4, pi/2 | H0, S2, EU-ZHZ, H, S1 |
| X+- | X(pi/4), X(-pi/4) = wire | HX, Two, ZC, S1, S2, Inverse |
| HH | H, H = wire | S2, S1, ZC, EU-ZHZ, X+-, H, IV |
| I_r | c = wire | HH, Inverse |

In "Two", H H is an inverse of c by the lemma before it, so c^4 = c^2 gives c^2 = 1. In "HH",
the exchange for pi/2 and -pi/2 writes H H as X(-pi/4) Z(pi) X(pi/4) X(-pi/4) Z(pi) X(pi/4)
with two scalars t p, and everything cancels.

This test covers completeness only together with the cited Theorems 1 and 2 of [V].

## 6. Minimality

An axiom R is not derivable from the others if there is an interpretation of diagrams that
respects both compositions and connectivity, in which all other axioms are true and R is
false. A property of diagrams that no other axiom changes, wherever it is applied, serves
the same purpose.

| Axiom | Property or interpretation | Source |
| --- | --- | --- |
| S1 | Number of spiders with four or more legs | [V], Section 2.4 |
| H | Number of X spiders with four or more legs | [V], Section 2.4 |
| B1 | Which boundaries are connected with each other | [V], Section 2.4 |
| E, or IV | Whether the diagram is empty | [V], Section 2.4 |
| EU-ZXZ | All phases multiplied by 9 | linearity in [V], Section 2.4 |
| EU-ZHZ | All phases multiplied by 0 | linearity in [V], Section 2.4 |
| EU | Two copies, one with exchanged colors; H exchanges the copies | [V], Appendix |
| S2 | Relations between bits | [SV], Section 4 |
| B2 | Matrices over dual numbers | [SV], Section 3 |

**Structural properties.** S1 is the only axiom that makes a spider with four legs from
smaller ones; H keeps the number of legs but changes the color; the other axioms contain
no such spider. Every axiom except B1 keeps the partition of the boundaries into connected
parts, and only E or IV has an empty side.

**Multiplication of phases.** Let k be an integer. Replacing every phase a by k a respects
composition. S1, S2, B1, B2, H, and IV stay true for every k, because their phases are free,
added, or zero. E and EU contain pi/4 and pi/2 and stay true if k - 1 is divisible by eight.
The Euler exchanges are not linear. For EU-ZHZ, k = 0 turns the axiom for a1 = a2 = 0 into
H = wire, which is false. For EU-ZXZ, k = 9 fails for three phases pi/4, whose right side is
irrational; the test compares floating-point matrices, equal up to 1e-12 before and
different by more than 0.1 after the multiplication.

**Two copies.** Replace each wire by two wires, Z(a) by Z(a) on the first and X(a) on the
second copy, X(a) by the opposite pair, and H by a crossing. Every axiom whose two sides
stay equal under an exchange of colors remains true, and H holds because crossings on all
legs exchange the copies. EU fails: a crossing connects the two copies and the right side
does not.

**Relations.** Each wire carries a bit. Z spiders and H allow only the value zero on all legs.
X spiders do the same, except X(0) with two legs, which is a wire. All axioms other than S2
hold, while Z(0) with two legs is not a wire.

**Dual numbers.** Let e^2 = 0 and let a wire carry strings of three bits. With H0 the threefold
tensor power of H, N the antisymmetric matrix

```text
N|100> = |010> - |001>,  N|010> = |001> - |100>,  N|001> = |100> - |010>,
```

zero on other strings, and O = 1 + e N, set H' = O^-1 H0 O. It is symmetric with square one.
The Z spider has the entry exp(i |x| a) if all legs carry x, where |x| is the number of ones,
and the X spider is the Z spider with H' on every leg. For inputs 010, 010 and outputs 000,
001 the left side of B2 is -(sqrt(2)/4) e and the right side is zero.

The tests **check** for each axiom of both sets that the value is equal on both sides of
all other axioms and different for this one. The instances are phases in multiples of pi/4 with
small numbers of legs. For all other parameters the arguments above or the papers apply.

## 7. Rational phases

The minimal sets are complete with real angles. GeoZX has rational phases, and this
changes the result:

- An instance of an Euler exchange with an irrational right side is not available.
- Every rational EU-ZXZ exchange whose left phases are multiples of pi/12 stays true if all
  phases are multiplied by 9. All other axioms of ZX_opt stay true as well. So derivations
  with these exchanges prove only equations that stay true under this multiplication.
- Consider X(0) with one output and leaves Z(0), Z(2 pi/3), Z(4 pi/3). It equals X(0) with one
  output joined by three wires to Z(0): for x = 1, the products of 1 + r x and of 1 - r x over
  the cube roots of unity r are 1 + x^3 and 1 - x^3. This is an instance of cyclotomic
  supplementarity. After multiplication by 9 all leaves have phase zero, and the two sides
  differ by a factor of four.

A test **checks** these facts. So the exchanges on the tested grid are not enough to prove
every true equation between rational diagrams. Whether other rational exchanges would help
is not decided here. For phases in multiples of pi/4 the set CliffordT is complete by
[JPV], and all its intermediate diagrams stay in the fragment.

## 8. Summary of the evidence

| Statement | Status |
| --- | --- |
| Soundness of all axioms, multiples of pi/4, small numbers of legs | checked exactly |
| Soundness of rational Euler exchanges | decided exactly for each instance |
| I_r from ZX_opt and from ZX'_opt | checked by replay |
| Independence of each axiom in both minimal sets | checked on instances, with arguments for the rest |
| Completeness of ZX_full, ZX_C+T, the twelve axioms, ZX_V, ZX'_V | cited |
| Completeness of ZX_opt and ZX'_opt | cited, except the step for I_r |
| Completeness of rational derivations for all rational diagrams | not claimed; fails for the tested exchanges |
| Minimality of the twelve axioms of [JPV] | not claimed |

None of these statements is part of the Lean development. A theorem about completeness does
not give a procedure that finds derivations, and GeoZX has none.

The tests are `tests/axioms.rs`, `tests/euler_axioms.rs`, `tests/axiom_derivations.rs`, and
`tests/axiom_independence.rs`.

## References

- [W] Q. Wang, [Completeness of the ZX-calculus](https://arxiv.org/abs/2209.14894), version 2.
- [JPV] E. Jeandel, S. Perdrix, and R. Vilmart,
  [A Complete Axiomatisation of the ZX-Calculus for Clifford+T Quantum Mechanics](https://arxiv.org/abs/1705.11151),
  version 2.
- [V] R. Vilmart,
  [A Near-Optimal Axiomatisation of ZX-Calculus for Pure Qubit Quantum Mechanics](https://arxiv.org/abs/1812.09114),
  version 1.
- [SV] H. K. Stoltz and R. Vilmart,
  [Minimality of the Pure Qubit ZX Calculus](https://arxiv.org/abs/2608.14872), version 3.
