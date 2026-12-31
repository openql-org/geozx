<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Connectivity-constrained program routing

`routing::route(&Program, &CouplingMap, RoutingOptions)` returns a new Program
whose CNOTs use only allowed hardware edges. The complete linear map, global
scalar and ordered logical interface are preserved. The source is immutable.
This feature handles the compact H/ZPhase/XPhase/Cnot Program representation;
it does not implicitly translate arbitrary Diagram operations.

Three functions share the topology, budgets, gate emission, and verification:

| Function | Choose it for |
| --- | --- |
| [`route_blocks`](#block-synthesis) | Fewer CNOT gates for circuits of CNOT and phase blocks |
| [`route_weighted`](#weighted-routing-and-retained-placement) | Costs per edge, native directions, or retained placements |
| `route` | The unweighted baseline: every CNOT separately, all wires restored after it |

`route_blocks` uses `route` for single gates and as the result to improve on.

## Topology and placement domain

A CouplingMap records native CNOT directions on physical wire indices
`0..qubits`. `new(qubits, edges, CouplingLimits)` creates undirected connectivity:
every edge permits CNOT in both directions. `new_directed(qubits, arcs, limits)`
permits only the supplied `(control,target)` directions. Both constructors reject
self-loops and out-of-range endpoints with InvalidQubit. Duplicate arcs are
canonicalized; opposite arcs are independent in a directed map. `allows(a,b)`
reports native permission in the specified direction and returns false for invalid
or identical endpoints.

A separate underlying undirected adjacency records weak connectivity for path
search: either native direction is sufficient to connect a pair. Neighbor order
is ascending, so shortest-path ties are deterministic and independent of arc-list
order. The map owns both views; callers cannot mutate one independently.

The program width must equal the topology width; otherwise routing returns
ShapeMismatch. Initial and final placement are both identity. Isolated vertices
and disconnected components are supported when no requested gate crosses
weak components. A required connection without a weak path returns NoRoute, even
for a zero-scalar program. No partial output program is returned on failure.

Physical wire indices are combinatorial positions, not SiteIds. This operation
on an unplaced R^0 program adds no geometry, Euclidean distances or Transport
edges. Geometric placement and movement remain explicit in the Circuit/Graph
APIs. In particular, this router cannot silently forget geometry from a source
graph. Extra hardware qubits and device calibration models are outside this contract.
Weighted costs and retained placements use the separate API below.

## Construction and correctness

For an already adjacent CNOT no SWAP is needed. For a remote CNOT,
breadth-first search on weak connectivity finds a shortest path
`p[0]=control,...,p[d]=target`.
SWAPs along `(p[0],p[1]),...,(p[d-2],p[d-1])` move the logical control next to
the target. A CNOT from `p[d-1]` to `p[d]` is followed by all these SWAPs in
reverse order. Each SWAP is encoded as CNOT(a,b), CNOT(b,a), CNOT(a,b).

Every logical adjacent CNOT, including those in SWAPs, is lowered to the native
direction. If `(control,target)` is allowed it is retained. Otherwise the reverse
native CNOT is conjugated by H on both qubits:

```text
CX(control,target) = (H tensor H) CX(target,control) (H tensor H).
```

For input bits x,y and output bits u,v, multiplying the defining H matrices gives

```text
(1/4) sum_{a,b in {0,1}} (-1)^[a*(x+u) + b*(y+u+v)]
    = delta(u,x) * delta(v,y XOR x).
```

The sums vanish unless both exponents have even coefficients; otherwise their
product is four. Thus the full matrix is exactly CNOT, with no extra global
phase or normalization. Only weak connectivity is required, even
when no directed path exists. Every output CNOT has a native permitted direction;
H is assumed available on every wire. Missing either direction at the local
lowering boundary returns NoRoute, without emitting an unsupported CNOT.

SWAP exactly permutes the two computational-basis bits, with no scalar or phase.
Conjugating the local CNOT by this permutation therefore acts on the original
logical control and target and restores all intermediate wires. This identity
holds on every computational-basis input, hence by linearity on arbitrary states,
including entangled spectator states. Original single-qubit gates retain their
order and logical indices; direction
corrections insert additional H gates around native CNOTs.

A routed CNOT at distance d emits `1+6*(d-1)` CNOTs and `2*(d-1)` SWAPs.
The report includes CNOT counts before/after, inserted SWAP count, direction_reversals,
added_hadamards and consumed work. Every direction reversal inserts exactly four
H gates, so added_hadamards equals four times direction_reversals. Reversals inside
both forward and restored SWAPs are included. Native CNOT count is unchanged by
this direction lowering. No cancellation of neighboring H gates is attempted.
All source phases and the explicit Cyclotomic8 scalar remain unchanged.
This conservative procedure is deterministic and preserves placement after every
gate. Shortest weak paths ignore direction-correction cost. They do not imply a
globally minimal CNOT count, H count, depth or cost;
no such optimization is claimed.

## Limits and verification

CouplingLimits defaults to 1024 vertices and 16384 supplied edges/arcs. Both limits
are checked before adjacency allocation; duplicate supplied edges/arcs still count
against the edge budget. Construction uses sparse sorted adjacency, with
`O(n+e)` storage and `O(n+e log(e+1))` sorting work in the worst case.

RoutingOptions contains ProgramLimits (default 64 qubits and 10000 input/output
gates), max_work (default 10000000), and Verification (default exact). Exceeded
program width/gate bounds return ProgramLimit. Routing work exhaustion returns
RoutingLimit. Limits are inclusive. Work charges one per input gate, one per
emitted native gate (including all direction-correction H gates), the weak control
degree for a coupling probe, twice the topology width
for each BFS allocation/reconstruction, and one per examined adjacency entry.
Topology construction and semantic verification have separate budgets. Work is
an algorithm-specific bound, not elapsed CPU time or an allocation-failure
recovery guarantee.

For m gates and r remote CNOTs, routing takes
`O(m + r*(n+e) + output_gates)` work apart from degree probes and final Program
validation and logarithmic native-direction lookups, with
`O(n+output_gates)` additional storage. There is no all-pairs
path table. Fixed-topology construction scales linearly with the gate count.
The scale fixture routes 100000 remote CNOTs on three wires into 700000 CNOTs
without constructing a matrix. A directed fixture lowers 100000 reverse-only
native CNOT requests into 100000 permitted CNOTs and 400000 H gates. These are
capacity tests, not comparative benchmarks.

Exact verification compares full matrices, including scalar. If the result is
structurally identical to the input, equality is established directly without
matrix evaluation. The report distinguishes Unchanged, ExactMatrix,
ExactMatrixWithSharedFactor, and NotRequested verification bases.
ExactMatrixWithSharedFactor records an exact gate-matrix comparison with the same
nonzero symbolic GlobalFactor retained on both sides. It is full map equality;
different global phases are not cancelled. UnsupportedPhase, EvaluationLimit, construction
limits and finite arithmetic overflow propagate for actual matrix comparisons;
there is no automatic unverified retry. Explicit NotRequested supports symbolic
phases and larger programs while recording that no matrix check was requested.
No numerical approximation substitutes for exact verification.

## Acceptance evidence

Tests enumerate every simple topology through four vertices, each ordered CNOT
pair and every computational-basis input, using independent reachability,
distance and bit-action definitions. They check allowed output edges, direction,
shortest-path counts and restoration of every spectator. Mixed H/X/Z phase and
CNOT circuits compare exact matrices including a nonunit scalar and phase.
Directed tests enumerate every directed simple topology on three vertices and
every orientation of a four-wire chain. A separate exact state-vector oracle uses
the defining H matrix and CNOT basis permutation, checks complete columns and
entangled spectators, and does not call a graph evaluator or tableau. Directed
mixed Clifford+T gates additionally compare exact matrices including source scalar.
Other tests cover deterministic ties, duplicate edges/arcs, unused disconnected wires,
zero-width and zero-scalar programs, symbolic phases, typed failure, inclusive
budgets, unchanged verification, phase-sensitive mismatch rejection and scale.

The [Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md) proves for
`route` that swaps, the local CNOT, and direction corrections preserve the complete matrix and
use native directions only, for any width, and the CNOT count above. It assumes admissible
paths, and does not cover the path search, `route_weighted`, or `route_blocks`.

```sh
cargo run --example route_circuit
```

## Weighted routing and retained placement

`WeightedCouplingMap::new` / `new_directed` take `(a,b,cost)` triples and a uniform
Hadamard cost. Costs are nonnegative u64 integers in caller-defined additive
units. Zero cost is valid. Duplicate native arcs select the smallest supplied
cost; supplied duplicates still count against CouplingLimits before allocation.
The underlying immutable CouplingMap retains native/weak connectivity. Cost
accounting uses u128 with checked aggregate addition. It introduces no floating
point rounding, probabilities, calibration interpretation or geometric sites.
`logical_cnot_cost` queries the cheapest exact local direction lowering, returning
NoRoute when neither native direction exists (including invalid endpoints).
`program_cost` sums native CNOT and H costs; XPhase/ZPhase cost zero in this model.
A nonnative CNOT gives NoRoute; a different width gives ShapeMismatch.

`route_weighted(program, map, WeightedRoutingOptions)` considers both the native
CNOT and four-H implementation through its reverse, even when both directions
exist. Ties prefer the forward implementation. It also considers both exact
three-CNOT SWAP decompositions and repeats the cheaper logical direction.

A reverse multi-source Dijkstra search minimizes the following per-CNOT model:
last edge = cheapest logical CNOT, earlier edges = cheapest logical SWAP times
2 for RestoreEachGate or 1 for RestoreAtEnd. Search excludes the target from
intermediate moves. Thus even an expensive direct native arc can lose to a longer
path. Sorted neighbors, heap order `(cost,vertex)`, and strict distance updates
make ties deterministic; zero-weight cycles cannot create cyclic predecessors.
The search is optimal within this fixed-target, moving-control path model, not
among all quantum circuit realizations.

RestoreEachGate undoes each move immediately. RestoreAtEnd (the default) tracks inverse
logical/physical permutations, maps every subsequent single-qubit gate and both CNOT operands,
then reverses the full movement history at the end. Both policies have identity input and
output placement. The report's placement_before_restore is a logical-to-physical map at the
instant before that final reversal. For RestoreEachGate it is identity. Retaining placement
can reduce movement substantially; it is a greedy strategy, not a guarantee of improvement.
Its path score omits the eventual final restoration cost, which is included in the reported
actual native_cost and restoration_swaps.

The invariant during retained placement is `physical_map = permutation *
logical_prefix`, including the complete scalar. A mapped gate conjugates its
logical action by the current permutation; a physical SWAP updates the
permutation only. Reversing all movement SWAPs removes that final permutation.
This proves preservation of all ordered wires, including entangled spectators.
All three strategies share the exact native-direction emitter and the final verifier.
Matrix checks are default; explicit NotRequested remains explicit in the report.

WeightedRoutingReport contains the normal RoutingReport, actual native_cost,
movement/restoration SWAP counts, and placement_before_restore. Count/cost scans
include every emitted direction correction. Initial permutation storage charges
2*n work; each path charges 2*n, each initialized neighbor, heap pop, scanned
neighbor and successful relaxation costs one; every original/emitted gate and
every final native-cost scan entry also costs one. Structural/program budgets and
work exhaustion remain atomic errors. There is no silently unverified fallback.

Each search uses O(n+e) auxiliary storage and O((n+e)*log(n+e+1)) work, apart
from sparse native cost lookups. Movement history and output storage are bounded
by emitted gates. Routing is linear in input gate count for a fixed topology;
no global mapping search, extra hardware qubits or optimal depth is claimed.
`route` ignores these costs.

```sh
cargo run --example weighted_routing
```

## Block synthesis

`route_blocks(program, map, options)` does not route single CNOT gates. It splits the program
at Hadamard gates into blocks of CNOT and phase gates and synthesizes each block for the
coupling graph. XPhase is H, ZPhase, H.

A block applies phases to parities of its input bits and then a linear map. Both are written
in terms of the current bits y on the vertices, so that a CNOT gate from c to t changes the
set of each parity that contains t by c. A parity on several vertices is shortened along a
tree of shortest paths: each vertex removed costs one gate, and each vertex passed one more.
Among the gates that shorten a cheapest parity, the search takes the one that helps the
other parities and the linear map most. A parity on one vertex becomes one phase gate.

For the linear map, a vertex is chosen whose removal does not disconnect the others. The
row of one wire and the dual row are reduced to this vertex, which is then not used again.
Between blocks a wire may stay at any vertex if this is cheaper. After the last block every
wire is at its own position, so the program is the same map as the source, including the
scalar.

The result is the best of four such searches and of `route`, each followed by
[local optimization](local-optimization.md). It never has more CNOT gates than the last one,
`cnot_routed`. `synthesized` tells whether a search or `route` gave the result, and a
synthesized result reports no SWAPs. For directed graphs reversed gates use H as above, and
local optimization is skipped if it would use a missing direction. The search is greedy, not
optimal, and ignores weights. Limits, errors, and verification are those of `route`;
`max_work` covers all searches together.

Tests compare random programs on paths, stars, grids, and directed graphs with complete
matrices, and wider ones by [diagram reduction](simplify.md). A CNOT gate at distance d on a
path with d >= 2 needs at most 4(d - 1) CNOT gates, since a parity over d + 1 vertices is
computed and removed.

```sh
cargo run --example route_blocks
```
