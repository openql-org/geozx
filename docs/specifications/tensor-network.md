<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Placed tensor networks

`tensor_network` handles tensors with arbitrary finite axis dimensions, each at a site
of a EuclideanSpace. ZX graphs are the special case of qubit spiders.

## Model

- `Tensor<T>` has exact row-major components; its first axis varies slowest. Zero
  dimensions and inconsistent sizes return ShapeMismatch.
- `TensorNetwork<R>` has a coefficient ring R, a space, placed tensors, bonds, and
  ordered open legs. R must be a commutative integral domain. A bond joins two unused
  legs of equal dimension, possibly of one tensor, which is a trace.
- Every leg must be bonded or open when the network is contracted. Violations return
  InvalidTensorNetwork.

`contract` sums over all bonds exactly and orders the result by the open legs. Each step
takes the connected pair with the smallest result; this is a heuristic, not an optimal
order. EvaluationLimits bounds bonds, entries of each tensor, and products.

`from_graph` converts a placed ZX graph, with outputs and then inputs as open legs. Its
contraction is the row-major matrix, and its wire cost equals that of the graph.

## Positions

`wire_cost` adds distance times log2(dimension) for each bond between different sites,
as an f64 estimate. Tensors on one site cost nothing. `relocate` changes the site of a
tensor and never the contracted value. `improve_placement` moves chosen tensors among the
registered sites while the estimate strictly decreases. It finds a local minimum over
registered sites only, not the minimum realization cost.

## Base change and cut ranks

`base_change` applies a map to every component. The caller supplies a ring homomorphism,
such as `PrimeField::reduce`, and contraction then commutes with it.

`Tensor::flattening_rank` is the exact rank over the fraction field, by elimination
without division. Intermediate coefficients can overflow, which is an error.

`PlacedState::from_network` contracts a network, places each open axis at the site of its
tensor, and tabulates every cut rank. It supplies general tensors to the
[directional functional](spectrum.md). Applying `base_change` first gives the functional
over a prime field. Ranks cannot grow under a homomorphism between domains, so the value
at a prime is at most the value in characteristic zero. It is smaller at primes dividing
all maximal minors of some cut that contributes. For [[1,1],[1,4]] with factors at
distance d, it is d in characteristic zero and 0 modulo 3.

`PlacedState::from_tensor` places each axis of one tensor at its own site, for example the
two outputs and two inputs of a [Yang-Baxter operator](topology.md). The functional then
depends on the tensor and the sites only. A network that realizes the tensor has its own
`wire_cost`, which is reported separately. On a line with sites 0 and 1, the identity on
two qubits with legs (i, j, k, l) at (0, 1, 0, 1) has value 0 and the swap has value 2; both
have value 2 at (0, 0, 1, 1). Neither value is a link or braid invariant.

The number of cuts grows as 2^(n-1) for n factors, bounded by `max_entries`. Ranks are
exact, while logarithms and lengths are f64. Tensor rank, extensions of prime fields,
heights, and densities over all primes are not implemented.

## Validation

Tests compare networks from ZX graphs with matrix evaluation, contraction with reduction
at a prime above 17, matrix products, traces, and outer products with values computed by
hand, and functionals with distances and ranks known in advance. This module has no Lean
proofs.

```sh
cargo run --example tensor_network
```
