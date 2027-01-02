# Changelog

All notable changes to `geozx` are recorded in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

### Added

- **Arithmetic tensor curves**: closed orbits, returns, and fiber products for abelian number
  fields, and elementary divisors, local prices, and projective heights of exact matrices over
  `Z[1/2, exp(i pi/4)]`. Exact rational numbers as a coefficient ring, with valuations, the
  product formula, and projective heights of rational tensors. Local systems on closed orbits
  with monodromies from matrices, braids, and unitary diagrams, and their finite Euler products.
  Representations of Galois groups of abelian fields, with their factors at ramified primes and
  bounds for truncated Artin L-functions.
  The [contract](docs/specifications/arithmetic-curve.md) states which
  parts of the theory are not represented.
- **Characteristic polynomials and traces**: `LinearMap::characteristic_polynomial` and
  `trace_powers` over any coefficient ring, `Graph::trace`, and traces of the powers of a diagram
  from closed diagrams.
- **Finite models for arithmetic curves**: exact relative errors at the places of Q and residues
  modulo prime powers, action groupoids of finite groups, semidefinite forms with their
  quotients, cochain complexes with harmonic vectors, and spectra of unitary monodromies on
  circles. `RationalMatrix` gives exact ranks, kernels, and inverses.
- **Equivalence of diagrams**: `check_diagram_equivalence` compares diagrams in which qubits start
  or end, and returns the exact ratio of proportional maps
  ([#6](https://github.com/openql-org/geozx/issues/6)).
- **Names of limits**: `Error::limit` returns the option or argument whose limit is exceeded, and
  error messages show it ([#5](https://github.com/openql-org/geozx/issues/5)).

### Changed

- The variants of `Error` for exceeded limits, such as `EvaluationLimit`, hold the name of the
  limit as an `Option<&'static str>`. Code that matches on them needs a pattern such as
  `EvaluationLimit(_)`. `Error::code` is unchanged.

### Fixed

- `simplify` no longer adds two spiders for the first plain boundary of a spider with several
  boundaries ([#4](https://github.com/openql-org/geozx/issues/4)).

## [0.0.1] - 2026-12-31

Initial release: a Rust core for geometric ZX-calculus without dependencies. Scalars,
global phases, and rational angles are exact, and every search has a resource limit. Only
the latest stable Rust release is supported. The API can change before version 1.0.

### Added

- **Diagrams**: placed ZX diagrams with transport costs and directed distances that compare
  them, exact and approximate evaluation, audited local rewrites, complete sets of axioms with
  recorded derivations, reading and writing as JSON, and output as DOT and SVG.
- **Simplification**: reduction to interior, Clifford, full, and third-order levels, circuit
  extraction, gflow and Pauli flow, measurement patterns, Pauli webs, sums for amplitudes,
  and rank decompositions.
- **Circuits**: OpenQASM 2 with measurement, reset, and conditions; local, phase-block, and
  Pauli-rotation optimization; phase teleportation and further reduction of T counts; routing
  to coupling graphs; Clifford states; and equality checks for wide circuits without matrices,
  which can be undecided.
- **ZH diagrams**: H-boxes of any arity over exact rings, with simplification, evaluation,
  and conversion to and from ZX diagrams.
- **Tensor networks and cut ranks**: placed networks of any dimension over exact rings,
  geometric cut-rank functionals, and rank bounds for shared labels.
- **Topology**: braids, Yang-Baxter operators, and functors from braids to circuits, ZX
  diagrams, and matrices; planar link diagrams, knot groups, Jones polynomials, and Khovanov
  homology over prime fields.
- **Command line**: `inspect`, `optimize`, `extract`, `route`, `matrix`, `compare`,
  `amplitude`, `graph`, `rank-width`, `random`, and `link`.
- **Proofs**: an optional [Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md)
  in the repository, not in the package, for mathematical identities behind the algorithms.
  It does not verify the Rust code.

The [contracts](docs/specifications) state the domain, conventions, and limits of each part.
