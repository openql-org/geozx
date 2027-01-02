<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2027 OpenQL Project
-->

# Orbits, prices, and heights on arithmetic tensor curves

`arithmetic_curve` covers the finite, computable data of
[The arithmetic tensor curve](https://github.com/openai/math/blob/main/preprints/The-arithmetic-tensor-curve-December-30-2026/guide/guide.pdf):
the closed orbits over primes with their field covers, local systems with finite Euler
products, the prices of matrices at the places of a number field, and valuations, heights, and
local errors of rational tensors. It also has finite models of quotients, cohomology, and
spectra. Below, "Paper I" is the first paper of that series.

The series attaches to a number field F a stack with an action of the real line, the flow. A
prime v with residue field of q elements gives a closed orbit of period log q, and an
archimedean place gives a fixed point. The preprint states far-reaching results about zeros
of L-functions and Galois representations. This module neither uses nor verifies them. What
it computes rests on classical number theory and on the proof below.

## Fields and orbits

- `AbelianField` is the subfield of the n-th cyclotomic field that a subgroup H of the units
  modulo n fixes. By the Kronecker-Weber theorem every abelian number field occurs. Its
  **sheets** are its embeddings, the cosets of H. Two descriptions of one field with different
  n are different values.
- `orbits_over` returns one `ClosedOrbit` for each place v over a prime p. Write n = p^a m with
  m prime to p. Inertia consists of the units that are 1 modulo m, and its orbits on the sheets
  over v have e elements each. A lift of arithmetic Frobenius is p modulo m and 1 modulo p^a.
  It permutes the f inertia orbits cyclically, and each step is the flow for the time log p.
  The first return is therefore at f log p = log q (Paper I, Theorem 21.16).
- `fixed_points` returns the sheets over each archimedean place: the orbits of -1.
- `returns` lists every passage j log q with q^j up to a bound. `Return::weight` is
  (log q) q^(-j/2), its factor in the explicit formula. For F = Q and a smooth function h with
  compact support in x > 0,

```text
sum over returns of weight * h(time) + integral of exp(-x/2) h(x) / (1 - exp(-2x)) dx
  = integral of 2 cosh(x/2) h(x) dx - sum over nontrivial zeros s of the integral of
    exp((s - 1/2) x) h(x) dx.
```

  This is Weil's formula. The integral on the left belongs to the fixed point at infinity.
- `fiber_product` of the covers for L and E over Q has as many components as the degree of the
  intersection of L and E. Each is the cover for the compositum LE.

Times and periods use natural logarithms, since the flow for the time x multiplies degrees
by exp(x).

## Local systems

A local system on a circle is determined up to isomorphism by the conjugacy class of its
monodromy, the invertible map A of transport once around the circle.

- `Monodromy` holds A with its inverse. `new` checks the inverse law, and `unitary` takes the
  conjugate transpose as the inverse. Other maps are an InvalidLocalSystem. `after` composes the
  steps of a subdivided circle, and `power` gives the transport for any integer winding number.
- `of_braid` maps a braid by a [representation](topology.md), and `of_diagram` evaluates a
  diagram with a unitary map, including its scalar.
- `LocalSystem` assigns monodromies over one ring and of one rank to different closed orbits.

In `LocalSystem::new` the assignment of a map to an orbit is free input. It need not come from a
representation of a Galois or Weil group, and a braid does not determine a prime.

Let P(z) = det(1 - z A) for A of rank n, and t_j = tr(A^j). Both are exact:

- `LinearMap::characteristic_polynomial` computes P by Berkowitz's method, which has no
  divisions and is valid over every commutative ring.
- `LinearMap::trace_powers` uses Newton's identities in the direction that needs no division,
  t_k = -(k c_k + c_1 t_(k-1) + ... + c_(k-1) t_1) for P = 1 + c_1 z + ... + c_n z^n.
- `diagram_traces` composes a diagram D with itself j times, joins outputs to inputs, and
  evaluates the closed diagram. The value is t_j for the map of D, because joining a wire sums
  over one index. This is the ordinary trace. The quantum trace of `kauffman_trace` and the
  invariants of links under both Markov moves are different quantities.

Conjugate maps, and so conjugate braids, have equal P and t_j. Rewriting that preserves the
scalar preserves them too. A factor c changes P(z) to P(c z), so a diagram known only up to a
scalar has no definite P: the identity on one wire gives (1 - z)^2 and its negative (1 + z)^2.

For a finite set of orbits with periods log q,

```text
L(s) = product of 1 / P(q^(-s)),
-L'(s) / L(s) = sum of (log q) t_j q^(-j s) over the orbits and j >= 1.
```

The second sum runs over returns. It converges absolutely where q^(-Re s) times the spectral
radius of A is below one on every orbit. `euler_product` and `minus_log_derivative` use closed
forms at every s except near poles: a cancellation in P beyond the factor 2^-26 is a
NumericalPrecisionLoss. `minus_log_derivative_series` sums the first J rounds. If every A is
unitary and Re s > 0, then abs(t_j) <= n, and with r = q^(-Re s) the rest is at most

```text
sum over the orbits of n (log q) r^(J+1) / (1 - r).
```

The bound does not include rounding errors. `periodic_sum` replaces q^(-j s) by
q^(-j/2) h(j log q), which extends the sum over `Return::weight` to coefficients.

These methods need a `ComplexEmbedding` of the coefficient ring, which Q and Z[1/2, zeta] have
and prime fields do not. Entries 0 and 1 over F_2 are not complex numbers, and a solution of the
Yang-Baxter equation over F_2 need not be one over Q.

If p is unramified in an abelian field F, take for A the permutation of the sheets of F by
Frobenius at p. Each place v over p is a cycle of length f, so P(z) is the product of 1 - z^f,
and P(p^(-s)) is the product of 1 - q_v^(-s). The factors over Q are thus those of the Dedekind
zeta function of F.

**Representations of Galois groups.** `GaloisRepresentation` holds one matrix rho(g) for each
element g of the Galois group of an abelian field F over Q, and checks rho(1) = 1 and
rho(g h) = rho(g) rho(h) for all pairs. `character` gives rank one and `regular` the
permutations of the sheets. Let I be the inertia group at p and Phi a lift of arithmetic
Frobenius. The factor of the Artin L-function is

```text
P(z) = det(1 - z Phi | V^I) = det(1 - z e rho(Phi) | V),   e = (1 / |I|) sum of rho(i) over I.
```

The mean e is the projection onto the vectors V^I fixed by I. It commutes with rho(Phi), because
I is normal, so e rho(Phi) is rho(Phi) on V^I and zero on the kernel of e. Another lift of
Frobenius changes nothing, since e rho(i) = e. The polynomial keeps the length r + 1 of the rank
r, with zeros at the end at a ramified prime where vectors are lost. The entries of e must lie
in the ring, which can fail over Z[1/2, zeta] if |I| has an odd factor, but not over Q.

For a character this is the factor of the primitive Dirichlet character, whatever modulus
describes F. For `regular` it is the product of 1 - z^f over the places of F, also at ramified
primes.

`l_value` multiplies the factors at all primes up to N. The image of rho is finite, so the
eigenvalues of e rho(Phi) are zero or roots of unity. For x = Re s > 1 the logarithms of the
missing factors are therefore, in absolute value, at most

```text
sum over p > N and j >= 1 of r p^(-j x) / j <= r * sum over m > N of m^(-x)
                                             <= B = r N^(1 - x) / (x - 1),
```

because the powers p^j are different integers above N. The distance from the finite product L_N
to L(s) is at most |L_N| (e^B - 1). The bound does not include rounding errors. For x <= 1 there
is no bound.

## Prices of a matrix

Let M be a nonzero matrix over Z[1/2, zeta], zeta = exp(i pi/4), with its rows at one site
and its columns at another, at the distance d. These are the flattenings of the exact tensors
of Clifford+T diagrams. `CutPrices` takes a tensor and the axes that are rows, and computes
the elementary divisors c_1 | c_2 | ... | c_r over the Euclidean ring Z[zeta].

Let K = Q(zeta). A finite place v over p has the absolute value with |p| = 1/p, and the weight
n_v = e f / 4. All logarithms of prices and heights are to the base two, as in the
[cut-rank functionals](spectrum.md); Paper I uses natural logarithms.

| Quantity | Definition | Method |
| --- | --- | --- |
| Geometric price | d log r | `CutPrices::price` |
| Log norm at v | log of the largest absolute value of an entry, log of abs(c_1) | `PlaceDivisors::log_norm` |
| Local price at the scale s > 0 | d log(sum_i abs(c_i)^(s/d)) | `PlaceDivisors::price` |
| Gap at v | geometric price + s times log norm - local price | `PlaceDivisors::gap` |
| Height h(M) | sum over all places of n_v times log norm, with the Frobenius norm at infinity | `CutPrices::height` |

For d = 1 these are the prices of Paper I, Section 3; other distances follow from its scaling
rule. For d = 0 the gap is zero. The height is log(N) / 4 for the positive integer

```text
N = Norm(sum of the squared absolute values of the entries) / Norm(c_1),
```

with the norms from Q(sqrt 2) and K to Q. `height_index` returns N exactly. Neither N nor the
gaps change when M is multiplied by a nonzero scalar or transposed, and heights and gaps add
on tensor products.

**Product formula.** All gaps are nonnegative, and at every distance

```text
sum over finite v of n_v gap_v <= s (h(M) - log(r) / 2).
```

Proof. The gap is -d times the logarithm of the mean of the numbers abs(c_i / c_1)^(s/d), which
are at most one. So it is nonnegative. By the inequality of means it is at most s times
log abs(c_1) minus the mean of log abs(c_i). The product of the c_i generates the ideal of the
r by r minors. Let m be a nonzero minor. Then the sum over finite v of n_v log abs(c_1 ... c_r)
is at least that of n_v log abs(m), which by the product formula for m is minus the sum over
infinite v. Hadamard's inequality and the inequality of means bound abs(m) at an infinite place
by (|M| / sqrt(r))^r. Dividing by r and adding the log norms at infinity gives the claim.

The term log(r) / 2 makes the bound stronger than s h(M). In particular N >= r^2, with equality
for the identity. A unitary matrix has absolute value one at infinity and can have denominators
only at two. Its height is log(r) / 2 plus its log norm at two, the exponent of its denominator.

## Rational numbers and tensors

`algebra::rational::Rational` is a reduced fraction of `i128` integers, and `RationalField` is
its `Ring`, so placed networks and braid representations accept rational coefficients.

For a prime p and a nonzero rational number x = p^k a/b with a and b prime to p, `valuation`
returns k, and the absolute value is p^(-k). The valuation of zero is infinite and is returned
as None. `prime_valuations` lists all primes with k not zero, by trial division. By the product
formula the real absolute value times all of these is one. `absolute_value_product` evaluates
that product exactly for any part of the list.

A nonzero rational tensor is a rational multiple of exactly one vector of coprime integers a_i
whose first nonzero entry is positive, its primitive coordinates. At every prime the largest
absolute value of an a_i is one. Therefore only the place at infinity contributes to the
heights of `ProjectiveHeight`:

| Height | Norm at infinity | Exact index | Value |
| --- | --- | --- | --- |
| `sup` | Largest absolute value | H = max abs(a_i), `sup_index` | log H |
| `euclidean` | Frobenius norm | S = sum of a_i^2, `square_index` | log(S) / 2 |

The second is the height h above, and Paper I uses it. Passing from Q to K does not change it,
because the weights of the places over one place of Q add up to one; for a matrix over Z[1/2] the
index N is S^2. Both heights are unchanged by nonzero rational factors and add on tensor
products, where H and S multiply. A change of basis can change them: diag(100, 1) has H = 100
and the identity has H = 1.

**Local errors.** For a nonzero tensor T, an approximation U of the same shape, and a
`LocalNorm`, `relative_error` gives e = norm(T - U) / norm(T) exactly, or e^2 for the Frobenius
norm. The basis and the scale of U are fixed. `bits` is -log e, which is None for an exact match
and negative for e > 1, and `bits_per_copy` divides it by a number of tensor factors. `is_within`
decides e <= 2^(-b) for a rational b without rounding.

Theorem 2.2 of Paper I bounds a weighted sum of such rates by the height of T. Its hypothesis
asks for approximations of T^k with a fixed saving in an admissible price for arbitrarily large
k. A finite list of errors does not establish it, and no function here claims to check it. For
example, T = diag(1, 2/3) and U = diag(1, 0) have e = 1/2 at the prime two, but so do T^k and U^k
for every k, and the rate 1/k tends to zero.

`residue` maps a rational number whose denominator is prime to p to Z/p^N. It is a ring
homomorphism, and the p-adic absolute value of x - r is at most p^(-N) for the residue r.

## Action groupoids

`FiniteGroup` and `FiniteAction` check a multiplication table and an action of a group G on a
finite set X: closure, the neutral element, inverses, associativity, 1 x = x, and
(g h) x = g (h x). The objects of the groupoid X // G are the points, and each pair of g and x is
an arrow from x to g x, with (h, g x) after (g, x) equal to (h g, x). Arrows are not identified
when they have equal ends.

- `orbits` are the isomorphism classes, `stabilizer` gives the automorphisms of a point, and
  `cardinality` is the sum of 1 / |Stab(x)| over the orbits, which equals |X| / |G|.
- `product` lets G x H act on X x Y by independent elements, and `diagonal` lets one group act on
  both factors. They have different orbits in general.
- `transfer` gives the matrix of a weight on G, with the sum of the weights of all arrows x -> y
  at row y and column x. The trace of its m-th power is the weighted number of closed walks.
- `AbelianField::galois_action` is the regular action of the Galois group on the sheets. The
  transfer matrix of Frobenius at an unramified p is the permutation described above.

The curve of the preprint is a quotient of a presheaf on compact spaces by a compact group. A
finite groupoid is a model of the algebra of such quotients, not a finite quotient of the curve.

## Forms and cochain complexes

`GramForm` certifies by exact symmetric elimination that a rational symmetric matrix G is positive
semidefinite. A negative pivot, or a zero pivot with a nonzero entry beside it, disproves it. The
vectors e_k with positive pivots give a basis of the quotient by the null space. `projection` is
the matrix P with G = P^T M P for the positive definite metric M of the quotient.

`CochainComplex` holds rational matrices d_j with d_(j+1) d_j = 0 and positive definite metrics
G_j. The adjoint of d_j is G_j^(-1) d_j^T G_(j+1), and the Laplacian is d d* + d* d. For a
finite complex over Q its kernel meets every cohomology class in exactly one vector: if x is in
the kernel, pairing it with its image gives |d x|^2 + |d* x|^2 = 0, and the orthogonal complement
of im d_(j-1) in ker d_j represents ker d_j / im d_(j-1).

Heights of tensors are not quadratic forms in the tensor, and `GramForm` does not take them as
input. The pairings on elliptic curves and the harmonic forms of Paper II are not constructed.

## Spectra on circles

Let f be a section over a circle of length L with f(x + L) = A f(x) for a unitary map A. The
operator D = -i d/dx has the eigenvalues (a + 2 pi k) / L for every integer k and every
eigenvalue exp(i a) of A. `Monodromy::eigenphases` finds the eigenvalues of A exactly if they
are roots of unity of any order. An eigenvalue has degree at most n over Q(zeta) for the rank n.
If it is a root of unity, it is therefore a power of exp(2 pi i / m) for a multiple m of eight
with at most 4 n units modulo m, and m <= 32 n^2. Each candidate is tested in integers, and
multiplicities come from derivatives. `CircleSpectrum` lists the frequencies for -pi < a <= pi
and abs(k) <= M, and evaluates the trace of exp(i t D) and the product of s - 1/2 - i x over the
frequencies x.

Poisson summation relates the spectrum to returns. For an even Schwartz function h with Fourier
transform H(x), the integral of h(t) exp(-i t x) dt,

```text
sum of H(x) over the frequencies x = L * sum over all integers j of h(j L) tr(A^j).
```

The frequencies are those of one circle with its boundary condition. They are evenly spaced for
each eigenvalue and are not zeros of a zeta function. The product over frequencies is a finite
characteristic polynomial, not the regularized determinant of Paper IV.

## Limits of the claims

- The stack, its group of motions, arithmetic bundles and sections, harmonic forms, and the
  correspondences with automorphic and Galois representations are not represented. An
  admissible price of tensors with three or more sites exists by a compactness argument that
  gives no algorithm. Prices are therefore limited to matrices, where rank determines them.
- L(s) is a finite product. It has no archimedean factors, no functional equation, and no zeros,
  and nothing follows from it about zeros of completed L-functions. Invariants under inertia are
  taken for a `GaloisRepresentation`, and not for the free input of `LocalSystem::new`. Infinite
  images, nilpotent parts of Weil-Deligne representations, and the SU(2) blocks of the preprint
  are not implemented.
- Fields that are not abelian over Q are not implemented. Prices use the single field K.
- Orbits, polynomials, traces, divisors, valuations, primitive coordinates, indices of heights,
  relative errors, residues, groupoids, forms, and complexes are exact. Periods, values of L,
  prices, gaps, heights, bits, and spectra are `f64` estimates, not outward-rounded certificates.
- `EvaluationLimits` bounds components and work. Work counts the entries searched for pivots,
  trial divisors, and 2 p for each odd prime p that divides a divisor, so a large prime factor
  is an EvaluationLimit. Intermediate numbers outside `i128` are an ArithmeticOverflow.

## Validation

Tests compare splitting with the number of roots of quadratic equations and with orders of
residues, and returns with least common multiples and sums of characters. They check Weil's
formula with the first ten known zeros of the zeta function. Divisors are recovered from
seeded random products with known divisors, and gaps from closed formulas at primes of every
residue modulo eight. The product formula is checked on all of these matrices.
Rational valuations and heights are compared with worked examples, with sums over places for
small fractions, and with `CutPrices` for dyadic matrices.

Characteristic polynomials are compared with determinants by the Leibniz formula over Q,
Z[1/2, zeta], F_2, and F_7, and traces with matrix powers. For programs of the swap and the Bell
operator, traces agree between closed diagrams, repeated braid words, and polynomials, also after
exact simplification. Euler products are compared with closed values, with Catalan's constant
for the character modulo four, and with the places of five abelian fields.

Factors of all characters of five cyclotomic fields are compared with primitive Dirichlet
characters, and their products and the regular representations with the places of the fields, also
at ramified primes. Finite products are compared with closed values at s = 2 and their tails.
Eigenphases are checked for permutations with known cycles.

Residues are checked against their congruences. Groupoid laws are checked on all pairs of
arrows, orbit counts by Burnside's formula, and transfer traces by enumeration of walks and by
contraction of a ring of tensors. Semidefiniteness is compared with principal minors for all
symmetric matrices of size three in a range, and harmonic spaces with Betti numbers for seeded
random complexes and metrics. Both sides of Poisson summation are computed separately.

The optional [Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md) proves
the statements above about harmonic vectors, the elimination test, closed walks, cardinalities,
thresholds, and the product of 1 - z^f for the cycles of Frobenius. It does not verify the Rust
code, and the other results have no Lean proofs.

```sh
cargo run --example arithmetic_curve
cargo run --example euler_factors
cargo run --example finite_models
cargo run --example galois_characters
```
