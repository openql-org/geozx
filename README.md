# GeoZX

Geometric and quantitative ZX-calculus with exact scalars: a Rust library and a command line
tool. Diagrams of quantum circuits can have positions in space, so that they have transport
costs as well as linear maps.

See the [documentation index](https://github.com/openql-org/geozx/blob/main/docs/README.md), [architecture](https://github.com/openql-org/geozx/blob/main/docs/architecture.md),
[API contracts](https://github.com/openql-org/geozx/blob/main/docs/README.md#contracts), and [changelog](https://github.com/openql-org/geozx/blob/main/CHANGELOG.md). License: Apache-2.0.

## Status

GeoZX has no external crate dependencies and implements its mathematics independently of
existing ZX engines. It supports:

- **Diagrams**: graphs with explicit sites and transport costs, exact Clifford+T evaluation,
  exact rational phases, audited rewrites, and recorded derivations from axioms.
- **Simplification**: phase gadgets, circuit extraction, gflow and Pauli flow, measurement
  patterns, and Pauli webs.
- **Circuits**: OpenQASM 2 with measurement, reset, and conditions; optimization; routing;
  Clifford states; and equality checks without matrices, which can be undecided.
- **ZH diagrams**: H-boxes of any arity over exact rings.
- **Tensor networks**: placed tensors with any axis dimensions, and exact cut ranks in
  characteristic zero and over prime fields.
- **Topology**: braids, Yang-Baxter operators, links, knot groups, Jones polynomials, and
  Khovanov homology.

Geometric functionals of cut ranks are numerical estimates, by planar quadrature or seeded
Gaussian sampling, with the limitations described in the
[cut-rank contract](https://github.com/openql-org/geozx/blob/main/docs/specifications/spectrum.md).

Tensor rank and further arithmetic extensions remain future work. This is not a complete
implementation of ZX-calculus or a formalization of the full theories of quantitative monoidal
algebra or arithmetic tensor geometry. The API can change before version 1.0.

## Installation

Add the library to a Rust project, or install the `geozx` command:

```sh
cargo add geozx
cargo install geozx
```

Only the latest stable Rust release is supported; no minimum older version is declared
or tested. Run `rustup update stable` first. The next section is the smallest example of
the library, and `geozx --help` lists the commands.

## Construct a graph

```rust
use geozx::{EdgeKind, Graph, NodeKind, RationalPhase};
let mut graph = Graph::default(); // R^0: one standard site with coordinates []
let site = graph.space().standard_site().unwrap();
let input = graph.add_node(NodeKind::Boundary, site, None)?;
let z = graph.add_node(NodeKind::ZSpider, site, Some(RationalPhase::new(1, 4)?))?;
let output = graph.add_node(NodeKind::Boundary, site, None)?;
graph.add_edge(input, z, EdgeKind::Plain)?;
graph.add_edge(z, output, EdgeKind::Plain)?;
graph.set_boundaries(vec![input], vec![output])?;
graph.validate()?;
# Ok::<(), geozx::Error>(())
```

Phases are exact rational multiples of pi modulo 2. Overflow in intermediate
arithmetic is an error. Exact evaluation supports Clifford+T phases; other
rational phases return `UnsupportedPhase` without an implicit numerical fallback.

Scalars are retained: a nullary zero-phase Z-spider evaluates to 2, a nullary
pi-phase Z-spider evaluates to 0, and H uses its normalized convention.
Global phase is not discarded. `Error::code()` returns a static identifier equal
to the error variant name, without payload fields; Display retains diagnostics.
`Error::position(source)` gives the line and column of a syntax error. Later releases can
add error variants, so a match on `Error` needs a wildcard arm.

Boundary nodes have degree 1, H/identity nodes degree 2, and spiders arbitrary
nonnegative degree. Each boundary appears exactly once in either the ordered input
or output list. Builders may be incomplete; call `validate()` before consumption.
Self-loop endpoints are distinct legs, and parallel edges retain distinct IDs.

Plain/Hadamard edges must be local to one site. Connections between different sites
require explicit qubit `Transport` edges. Equal coordinates do not merge site IDs.
Display layout is independent of semantic coordinates. Coordinates, distances, and
distance sums use finite `f64` approximations; range failures return `GeometryOverflow`.

## Build and verify

The `cargo run` commands below, the scripts, and the Lean workspace need a copy of the
[repository](https://github.com/openql-org/geozx). The package contains the library, the
command, the Rust tests and examples, and the documentation. CI uses stable Rust for tests,
documentation, WASM compilation, formatting, Clippy, the full line/function coverage gate, the
package, the examples, and the command line.

```sh
cargo test
cargo fmt --all -- --check
cargo clippy --all-targets -- -D warnings
cargo doc --no-deps
cargo check --target wasm32-unknown-unknown
```

## Braids, links, and categories

Monoidal categories and functors connect braids to gate programs, ZX graphs, and exact
matrices. Braid closures give planar link diagrams, presentations of knot groups, Kauffman
bracket and Jones polynomials, and Khovanov homology over prime fields. Polynomials can be
evaluated at eighth roots of unity and in prime fields. Yang-Baxter operators of any dimension act
over exact rings; those on two binary factors are listed completely up to change of basis.
Homomorphisms of knot groups to SL_2 over prime fields are counted exactly. See the
[topology contract](https://github.com/openql-org/geozx/blob/main/docs/specifications/topology.md) and run
`cargo run --example braid_to_jones` or `cargo run --example yang_baxter_census`.

```rust
use geozx::{algebra::laurent::Laurent, topology::*};
let limits = TopologyLimits::default();
let trefoil = Braid::new(2, &[1, 1, 1], &limits)?;
let link = LinkDiagram::closure(&trefoil, &limits)?;
// t + t^3 - t^4, written in q = t^(1/2).
let expected = Laurent::new(&[(1, 2), (1, 6), (-1, 8)])?;
assert_eq!(jones_polynomial(&link, &limits)?, expected);
# Ok::<(), geozx::Error>(())
```

## Whole-circuit simplification

Phase teleportation merges non-Clifford phases without changing the other gates.
A [third-order search](https://github.com/openql-org/geozx/blob/main/docs/specifications/t-reduction.md) lowers T counts further, and local
optimization cancels CNOT gates through commuting gates.
Resynthesis simplifies the complete diagram and extracts a new circuit. Equivalence is
checked on diagrams, so the check also applies to wide circuits. It proves equality,
proportionality, or a difference, or returns `Undecided`. See the
[simplification contract](https://github.com/openql-org/geozx/blob/main/docs/specifications/simplify.md) for levels, exact amplitudes,
reading and writing JSON, DOT and SVG output, and rank decompositions.

```rust
use geozx::{phase_teleportation::*, qasm::*, simplify::*};
let source = "OPENQASM 2.0; include \"qelib1.inc\"; qreg q[3]; ccx q[0],q[1],q[2]; ccx q[0],q[1],q[2];";
let program = read_qasm2(source, QasmLimits::default())?;
let report = teleport_phases(&program, TeleportationOptions::default())?;
// Two Toffoli gates cancel, and so do all fourteen T gates.
assert_eq!((report.non_clifford_before, report.non_clifford_after), (14, 0));
let relation = check_equivalence(&program, &report.program, 1_000_000)?;
assert_eq!(relation, Equivalence::Equal);
# Ok::<(), geozx::Error>(())
```

## Placed tensor networks

Each tensor has a site, arbitrary axis dimensions, and exact coefficients in a chosen
ring. Moving a tensor changes the transport cost, never the contracted value. See the
[tensor network contract](https://github.com/openql-org/geozx/blob/main/docs/specifications/tensor-network.md).

```rust
use geozx::{*, algebra::ring::*, geometry::EuclideanMetric, tensor_network::*};
let mut space = EuclideanSpace::new(2);
let origin = space.add_site(Point::new(vec![0., 0.])?)?;
let far = space.add_site(Point::new(vec![3., 4.])?)?;
let mut network = TensorNetwork::new(PrimeField::new(5)?, space);
let a = network.add_tensor(origin, Tensor::new(vec![4], vec![1, 2, 3, 4])?)?;
let b = network.add_tensor(far, Tensor::new(vec![4], vec![1, 1, 1, 1])?)?;
network.bond(Leg { tensor: a, axis: 0 }, Leg { tensor: b, axis: 0 })?;
// Distance 5 times log2(4), and 1 + 2 + 3 + 4 = 0 modulo 5.
assert_eq!(network.wire_cost(&EuclideanMetric)?.value, 10.);
assert_eq!(network.contract(EvaluationLimits::default())?.data(), [0]);
# Ok::<(), geozx::Error>(())
```

Products of shared labels have an exact cut rank and a weighted length. If such a product is
split into a main part, an error divisible by a power of two, and a small real error, the
rank of the main part is bounded below. The
[two-error contract](https://github.com/openql-org/geozx/blob/main/docs/specifications/arithmetic-tensor.md) gives the proof and states
which parts of arithmetic tensor geometry are not implemented. Run
`cargo run --example two_error_bound`.

For arithmetic tensor curves, `arithmetic_curve` computes the closed orbits over the primes of
an abelian number field, the elementary divisors, local prices, and projective height of an
exact matrix, and the valuations and heights of rational tensors:

```rust
use geozx::{*, arithmetic_curve::*, tensor_network::Tensor};
// Over 2 the field Q(i) has one orbit with e = 2, and over 5 it has two.
let gauss = AbelianField::new(4, &[], 4)?;
assert_eq!(gauss.orbits_over(2)?[0].ramification(), 2);
assert_eq!(gauss.orbits_over(5)?.len(), 2);
let h = Cyclotomic8::inv_sqrt_two();
let hadamard = Tensor::new(vec![2, 2], vec![h, h, h, h.checked_neg()?])?;
let prices = CutPrices::new(&hadamard, &[true, false], EvaluationLimits::default())?;
// Half from the rank, and half from the denominator sqrt(2).
assert_eq!(prices.height(), 1.);
// The rational matrix diag(1, 2/3) has the primitive coordinates 3, 0, 0, 2.
use geozx::algebra::rational::Rational;
let (zero, one) = (Rational::ZERO, Rational::ONE);
let matrix = Tensor::new(vec![2, 2], vec![one, zero, zero, Rational::new(2, 3)?])?;
let height = ProjectiveHeight::new(&matrix, EvaluationLimits::default())?;
assert_eq!((height.sup_index(), height.square_index()), (3, 13));
# Ok::<(), geozx::Error>(())
```

A braid representation or a unitary diagram gives the monodromy of a local system on an orbit,
with an exact Euler factor:

```rust
use geozx::{*, algebra::rational::{Rational, RationalField}, arithmetic_curve::*};
use geozx::{numeric::Complex64, representation::*, topology::*};
let context = LinearContext::new(RationalField, 2, EvaluationLimits::default())?;
let swap = BraidRepresentation::new(YangBaxterOperator::swap(&context)?, context);
let crossing = Braid::new(2, &[1], &TopologyLimits::default())?;
let monodromy = Monodromy::of_braid(&swap, &crossing)?;
let orbit = AbelianField::rationals().orbits_over(2)?.remove(0);
let system = LocalSystem::new(vec![(orbit, monodromy)])?;
// det(1 - z A) = 1 - 2z + 2z^3 - z^4, and its inverse at z = 1/2 is 16/3.
let expected = [1, -2, 0, 2, -1].map(|n| Rational::integer(n).unwrap());
assert_eq!(system.factors()[0].polynomial(), expected);
assert!((system.euler_product(Complex64::ONE)?.re - 16. / 3.).abs() < 1e-12);
# Ok::<(), geozx::Error>(())
```

The curve itself is not represented. The
[arithmetic curve contract](https://github.com/openql-org/geozx/blob/main/docs/specifications/arithmetic-curve.md)
states what is computed and proves the bound of all gaps by the height. Run
`cargo run --example arithmetic_curve` and `cargo run --example euler_factors`. Representations
of Galois groups give the factors of Artin L-functions at all primes, with a bound for the
truncated product; see `cargo run --example galois_characters`. The same module
has exact local errors of rational tensors, action groupoids, cochain complexes with harmonic
vectors, and spectra on circles; see `cargo run --example finite_models`.

## ZH diagrams

An H-box with parameter a multiplies by a when all of its legs are one, so CCZ is a single
box. Parameters come from any exact ring, and nodes keep their sites. See the
[ZH contract](https://github.com/openql-org/geozx/blob/main/docs/specifications/zh.md).

```rust
use geozx::{*, algebra::ring::CyclotomicRing, zh::*};
let mut d = ZhDiagram::new(CyclotomicRing, EuclideanSpace::new(0))?;
let site = d.space().standard_site().unwrap();
// Two Hadamard boxes in a row are twice a wire.
let ends = [d.add_node(ZhKind::Boundary, site)?, d.add_node(ZhKind::Boundary, site)?];
let h = d.add_node(ZhKind::H(Cyclotomic8::integer(-1)), site)?;
let k = d.add_node(ZhKind::H(Cyclotomic8::integer(-1)), site)?;
for (a, b) in [(ends[0], h), (h, k), (k, ends[1])] {
    d.connect(a, b)?;
}
d.set_boundaries(vec![ends[0]], vec![ends[1]])?;
d.simplify(ZhOptions::default())?;
assert_eq!((d.nodes().count(), *d.scalar()), (3, Cyclotomic8::integer(2)));
# Ok::<(), geozx::Error>(())
```

## Command-line interface

The [CLI](https://github.com/openql-org/geozx/blob/main/docs/cli.md) supports QASM inspection, optimization, extraction, comparison,
single amplitudes, weighted routing, exact or explicitly approximate matrix output,
graph conversion and drawing, random circuits, and link invariants. Transform commands
report the exact global phase, costs, T counts and verification on stderr, and write the
global phase as QASM gates with `--keep-global-phase`. Circuits with measurement, reset and
`if` can be inspected, compared and drawn.

```sh
cargo run -- --help
cargo run -- optimize examples/data/remote.qasm
cargo run -- route --coupling 0:1:1,1:2:1 examples/data/remote.qasm
```

## Circuit construction

The [circuit API](https://github.com/openql-org/geozx/blob/main/docs/specifications/circuits.md) builds H, Z/X phase, and CNOT
gates with explicit qubit sites and exact normalization. Gates are appended in
application order; nonlocal CNOT requires explicit movement to a common site.

```rust
use geozx::{Graph, circuit::{Circuit, Gate}};
let space = Graph::default().space().clone();
let site = space.standard_site().unwrap();
let mut circuit = Circuit::new(space, vec![site, site])?;
circuit.append(Gate::H(0))?;
circuit.append(Gate::Cnot { control: 0, target: 1 })?;
let graph = circuit.into_graph();
graph.validate()?;
# Ok::<(), geozx::Error>(())
```

`Circuit::move_qubit(qubit, destination)` appends explicit transport and updates
the current output site reported by `sites()`. Input sites remain fixed, and
every transport term is retained until an explicit rewrite. Gate append edits
only the affected wires and keeps spectator wiring and boundary IDs stable. The runnable
example moves a control qubit, applies CNOT, returns it, and audits path simplification:

```sh
cargo run --example remote_cnot
```

## Exact evaluation

The [semantics contract](https://github.com/openql-org/geozx/blob/main/docs/specifications/semantics.md) defines matrix ordering,
scalar conventions, and resource limits. Default limits are 128 edges, 4096 output or
intermediate factor entries, and 2,000,000 work units. The default evaluator uses exact variable
elimination; `evaluate_reference` retains independent edge-end enumeration.
Intermediate factor size or work can reject graphs below the edge limit. Coefficients use
finite `i128` arithmetic, not arbitrary precision.

The scalar of a graph is the product of `scalar()` and `factor()`; large Clifford
normalizations can stay factored. Use `Diagram::to_factored_graph` for large structural
pipelines. See [deferred normalization](https://github.com/openql-org/geozx/blob/main/docs/specifications/semantics.md#deferred-graph-normalization).

```rust
use geozx::{evaluate, EvaluationLimits, Graph, NodeKind, RationalPhase, Cyclotomic8};
let mut graph = Graph::default();
let site = graph.space().standard_site().unwrap();
graph.add_node(NodeKind::ZSpider, site, Some(RationalPhase::ZERO))?;
let scalar = evaluate(&graph, EvaluationLimits::default())?;
assert_eq!(scalar.data(), &[Cyclotomic8::integer(2)]);
# Ok::<(), geozx::Error>(())
```

## General gates and exact global factors

The [diagram builder](https://github.com/openql-org/geozx/blob/main/docs/specifications/diagrams.md) adds CZ, SWAP, rotations,
U3, controlled rotations/U, RXX/RZZ, controlled SWAP, arbitrary finite X/phase
control lists, and zero preparation/projection. RationalAngle preserves full
rotation periods, while GlobalFactor stores powers of sqrt(2) and arbitrary
rational pi phases without expanding them. If a common global-phase denominator
exceeds i128, the builder retains exact phase terms as closed ZX components.
Vertex limits are checked atomically.

```rust
use geozx::{EuclideanSpace, RationalAngle, diagram::{DiagramBuilder, DiagramLimits, Operation}};
let space = EuclideanSpace::new(0);
let site = space.standard_site().unwrap();
let mut builder = DiagramBuilder::new(space, vec![site], DiagramLimits::default())?;
builder.append(Operation::Rz { qubit: 0, angle: RationalAngle::new(1, 3)? })?;
let diagram = builder.finish(); // Includes exp(-i*pi/6), not discarded global phase.
let approximate = diagram.evaluate_complex(geozx::EvaluationLimits::default())?;
assert_eq!(approximate.data().len(), 4);
# Ok::<(), geozx::Error>(())
```

Exact Cyclotomic8 evaluation remains a separate bounded domain; arbitrary-angle
numerical contraction is explicitly approximate. Stable wire IDs survive
projection; the diagram reports the ordered surviving output IDs. Construction
is tested with 100000 CNOTs and supplied independent Qiskit reference matrices.

## Graph simplification and circuit extraction

The [graph-like contract](https://github.com/openql-org/geozx/blob/main/docs/specifications/graphlike.md) defines color
conversion, simple-graph normalization, local complementation, and Pauli pivot
elimination. The [extraction contract](https://github.com/openql-org/geozx/blob/main/docs/specifications/extraction.md) defines
circuit extraction, producing gates and an explicit scalar without relying on the
input circuit's construction history. `simplify::extract_program` runs the same extraction
on any diagram and is the usual choice; the workflow below keeps the site of the graph.

The workflow is `graphlike::normalize`, `GraphLike::reduce`, then
`extraction::extract`. Exact verification is the default; all stages propagate
resource and arithmetic errors. Transport and multiple occupied sites require an
explicit choice of how to handle geometry before this ordinary ZX workflow.
Extraction is bounded and can return `ExtractionStalled`; it does not promise
optimal gate counts or support for every unitary diagram.

```sh
cargo run --example extract_circuit
```

The [flow API](https://github.com/openql-org/geozx/blob/main/docs/specifications/gflow.md) supplies focused XY gflow witnesses
and an independent validator; `extract_certified` returns a circuit and witness.
The separate [Pauli flow API](https://github.com/openql-org/geozx/blob/main/docs/specifications/pauli-flow.md) searches and checks
explicit XY/XZ/YZ/X/Y/Z labels, including extended-plane gflow. Its structural
certificates do not change the meaning of ZX spider tensors.
The [measurement-pattern extractor](https://github.com/openql-org/geozx/blob/main/docs/specifications/measurement-pattern.md)
uses inferred XY/X/Y flow to produce preparation, CZ, measurements, feedforward,
and exact branch phases. Every completed corrected branch retains the source
linear map; measurement elimination into a unitary gate list remains separate.
[Phase-gadget optimization](https://github.com/openql-org/geozx/blob/main/docs/specifications/phase-gadgets.md) merges equal
parity phases in CNOT/ZPhase blocks, with T/CNOT counts, candidate costs, and
verification. Its default policy retains individual blocks when CNOT count would grow or a
candidate exceeds its gate budget, preserving improvements in other blocks.
Unchanged programs are verified structurally without matrix evaluation.
`Program::to_diagram(limits)` retains large normalization factors separately;
`to_graph()` requires those factors to fit bounded Cyclotomic8 arithmetic.
The [QASM API](https://github.com/openql-org/geozx/blob/main/docs/specifications/qasm.md) implements a strict subset of OpenQASM 2 and
rejects unsupported semantics or unrepresentable global scalars. `read_qasm2` reads unitary
circuits, and `read_qasm2_dynamic` also reads measurement, reset, and `if`.
`read_qasm2_diagram` additionally imports rational-angle rotations, U3 and controlled
or many-control gates directly into Diagrams with full phase retention. It uses
explicit Qiskit named-gate phase conventions, including for primitive U.

```sh
cargo run --example optimize_qasm
```

## Graph phase-gadget fusion

The [graph gadget API](https://github.com/openql-org/geozx/blob/main/docs/specifications/graph-gadgets.md) recognizes internal
zero-axel phase gadgets with identical nonempty support and merges their phases.
Zero sums remove both gadgets. Exact normalized-H factors, ordered boundaries,
site identity and global scalars are retained under explicit work/step limits.
This structural pass is separate from circuit phase-block resynthesis.

```sh
cargo run --example fuse_graph_gadgets
```

## Measurement and classical control

Programs with measurement, reset, and classically controlled gates become one diagram whose
phases depend on the outcomes. It is simplified and compared for all outcomes at once. See
the [contract](https://github.com/openql-org/geozx/blob/main/docs/specifications/classical-control.md) and
`cargo run --example classical_control`.

## Pauli webs

Stabilizers and detecting regions of a diagram are found without evaluating it, and Pauli
errors are detected or moved to the boundary with exact signs. See the
[contract](https://github.com/openql-org/geozx/blob/main/docs/specifications/pauli-web.md) and `cargo run --example pauli_webs`.

## Synthesis from Pauli rotations

Programs with few non-Clifford phases are rewritten as rotations about Pauli axes and one
final Clifford operator, and synthesized with fewer CNOT gates. See the
[contract](https://github.com/openql-org/geozx/blob/main/docs/specifications/pauli-synthesis.md) and
`cargo run --example near_clifford`.

## Local gate optimization

[Local optimization](https://github.com/openql-org/geozx/blob/main/docs/specifications/local-optimization.md) cancels H/CNOT
pairs across disjoint-wire operations, merges X/Z phases and reduces H-phase-H
conjugations. It retains the full scalar and works with symbolic rational phases
without matrix evaluation. Reports include gate, CNOT and dependency-depth costs.
The linear frontier algorithm supports large Programs under explicit limits.

```sh
cargo run --example optimize_local
```

## Connectivity routing

The [routing API](https://github.com/openql-org/geozx/blob/main/docs/specifications/routing.md) translates Program CNOTs to an
explicit undirected or directed coupling graph using deterministic shortest weak
paths. Reverse-only native CNOTs use exact H conjugation. SWAPs are
uncomputed after each remote gate, preserving logical wire order, phases and the
complete scalar. Reports include added SWAPs, CNOT counts, direction reversals,
added H gates and verification basis.
Topology is separate from geometric sites and Transport semantics.

```sh
cargo run --example route_circuit
```

The separate weighted router accounts for native direction and Hadamard costs
and can retain placement between gates, restoring every logical wire at the end.
Reports include actual integer cost, movement and restoration counts. Greedy
placement and weighted paths do not guarantee globally optimal circuit cost.

```sh
cargo run --example weighted_routing
```

`routing::route_blocks` instead synthesizes [whole blocks](https://github.com/openql-org/geozx/blob/main/docs/specifications/routing.md#block-synthesis)
of CNOT and phase gates along the coupling graph, usually with far fewer CNOT gates.

## Clifford-state simulation

The separate [stabilizer API](https://github.com/openql-org/geozx/blob/main/docs/specifications/stabilizer.md) simulates pure
Clifford density states using tableaux, with exact Pauli expectations, selected
measurement branches, and conditional gate application. It supports large widths
without dense matrices. Its equality is equality of normalized density states;
ket global phase and scalar-weighted maps belong to other APIs. The separate
`equivalent_clifford_programs_up_to_global_phase` compares complete Clifford
unitaries through both Pauli bases, with exact unit-scalar validation.

```sh
cargo run --example stabilizer
```

## Program composition

Unplaced programs support `adjoint(limits)`, `compose(&rhs, limits)` (rhs first),
and `tensor(&rhs, limits)` (self on the more significant wires). They retain exact
scalars and symbolic phases without evaluating matrices. See the
[program contract](https://github.com/openql-org/geozx/blob/main/docs/specifications/phase-gadgets.md#program-algebra).

```sh
cargo run --example program_algebra
```

## Adjoint

`Graph::adjoint()` exchanges ordered inputs/outputs and conjugates phases and
scalars while preserving geometry and graph IDs. `Matrix::adjoint(limits)`
computes the exact conjugate transpose. Both return new values and propagate
checked errors. An adjoint is an inverse only for unitary maps.

```rust
use geozx::{Graph, evaluate, EvaluationLimits};
let graph = Graph::default();
let limits = EvaluationLimits::default();
assert_eq!(graph.adjoint()?.adjoint()?, graph);
assert_eq!(evaluate(&graph.adjoint()?, limits)?, evaluate(&graph, limits)?.adjoint(limits)?);
# Ok::<(), geozx::Error>(())
```

## Axioms

The axioms of published complete ZX-calculi are available as exact replacements in both
directions: twelve for Clifford+T, and two minimal sets for all angles. Sequences of steps
can be recorded, checked against one set, reused as lemmas, and replayed as proofs. Phases
stay rational, and there is no automatic proof search. The
[theory](https://github.com/openql-org/geozx/blob/main/docs/specifications/zx-completeness.md) explains completeness and minimality and
lists what is checked and what is cited. See the
[axiom contract](https://github.com/openql-org/geozx/blob/main/docs/specifications/zx-axioms.md) and run
`cargo run --example zx_axioms`.

## Audited rewrites

See the [rewrite contract](https://github.com/openql-org/geozx/blob/main/docs/specifications/rewrites.md). By default, changes
are committed only after exact tensor comparison succeeds. Unsupported phases,
evaluation limits, and overflow roll back the entire operation.

```rust
use geozx::rewrite::{simplify, RuleId, StopReason, Verification};
use geozx::{EdgeKind, Graph, NodeKind, RationalPhase};
let mut graph = Graph::default();
let site = graph.space().standard_site().unwrap();
let a = graph.add_node(NodeKind::ZSpider, site, Some(RationalPhase::new(1,4)?))?;
let b = graph.add_node(NodeKind::ZSpider, site, Some(RationalPhase::new(1,4)?))?;
graph.add_edge(a, b, EdgeKind::Plain)?;
let report = simplify(&mut graph, &RuleId::ALL, 16, Verification::default())?;
assert_eq!(report.steps.len(), 1);
assert_eq!(report.stop, StopReason::NoMatch);
# Ok::<(), geozx::Error>(())
```

Some loops and multiple connections do not satisfy the conditions of any rule.
Exhausting matches does not establish a complete normal form. Explicitly selecting
`Verification::NotRequested` permits symbolic or larger diagrams and records that
individual tensor equality was not checked.

Local ZX rules preserve symbolic transport cost terms. Direct transport rewrites
audit their term replacement using the triangle inequality rather than a rounded
numerical comparison. `RuleId::ZX` selects six local rules, including zero-phase Hopf and
bialgebra reductions with explicit scalar factors. `GEOMETRIC` selects three transport and
relocation rules, and `ALL` selects all nine.

## Geometry

See the [geometry contract](https://github.com/openql-org/geozx/blob/main/docs/specifications/geometry.md).
`wire_cost(&graph)` returns an **approximate realization cost**, the sum of qubit
transport lengths. It does not compute a minimum cost.

`forget_geometry()` explicitly maps all sites to one point. `embed_at()` places an
ordinary ZX graph at one selected site. `isometric_embed(n)` appends zero coordinates
while preserving site IDs and costs.

```rust
use geozx::{EuclideanSpace, Point};
let mut space = EuclideanSpace::new(2);
let a = space.add_site(Point::new(vec![0.,0.])?)?;
let b = space.add_site(Point::new(vec![3.,4.])?)?;
assert_eq!(space.distance(a,b)?, 5.0);
assert_eq!(space.isometric_embed(3)?.distance(a,b)?, 5.0);
# Ok::<(), geozx::Error>(())
```

```sh
cargo run --example local_rewrite
cargo run --example geometry_transport
```

Internal relocation shortens phase-gate detours and moves GHZ hubs to better
registered sites using outward Euclidean cost bounds. The
[geometry strategies](https://github.com/openql-org/geozx/blob/main/docs/specifications/geometric-strategies.md) also expose
explicit multisite hub normalization/reduction/extraction and flow, custom metrics,
and verified user rewrite proposals. PlacedState::from_graph connects supported
pure graph/copied-graph diagrams directly to cut-rank evaluation.

```sh
cargo run --example geometry_pipeline
```

## Quantitative comparisons and composition

The [quantitative contract](https://github.com/openql-org/geozx/blob/main/docs/specifications/quantitative.md) separates exact tensor
semantics, numerical cost comparison, and locally certified directed rewrites.
Unsupported evaluation returns `Unknown`, not an assumed infinite distance.
Finite distances use approximate realization costs; numerical tolerances do not
prove equality or authorize a rewrite.

`Graph::tensor` and `Graph::compose` require the same complete site table.
`tensor_compatible` and `compose_compatible` explicitly merge compatible registries
when shared site IDs have identical coordinates, preserving unused sites.
Composition retains transport generators and their additive ideal costs rather
than silently shortening paths. `compose` applies self after rhs. The right
operand receives fresh graph IDs; coordinates and display layouts are preserved.

```rust
use geozx::{Cyclotomic8, EvaluationLimits, Graph};
use geozx::quantitative::{compare, DirectedDistance, NumericalPolicy, SemanticRelation};
let before = Graph::default();
let mut after = before.clone();
after.multiply_scalar(Cyclotomic8::integer(2))?;
let result = compare(&before, &after, EvaluationLimits::default(), NumericalPolicy::default())?;
assert_eq!(result.semantics, SemanticRelation::Different);
assert_eq!(result.distance, DirectedDistance::Infinite);
# Ok::<(), geozx::Error>(())
```

```sh
cargo run --example quantitative_comparison
```

## Coverage

In the repository, with Python 3 and LLVM tools matching rustc's LLVM major version:

```sh
python3 scripts/coverage.py --check
```

The gate requires 100% line and function coverage of every executable Rust core
source in `src/`. Tests, examples, and documentation examples are outside the
measurement denominator; core error handling is included. HTML/JSON reports are
written to `target/coverage/`. See the [coverage guide](https://github.com/openql-org/geozx/blob/main/docs/coverage.md).

Region coverage is reported separately and includes unexecuted `?` propagation
paths. Branch coverage is not measured by this stable toolchain configuration;
100% line/function coverage does not mean 100% branch coverage.

## Contributing

See [CONTRIBUTING.md](https://github.com/openql-org/geozx/blob/main/CONTRIBUTING.md) for review, authorship, required AI
assistance disclosure, contributor checks, and the
[branch strategy](https://github.com/openql-org/geozx/blob/main/CONTRIBUTING.md#branches-and-releases). In the repository, author
identities are maintained in `.mailmap`, and `AUTHORS` is generated with
`node scripts/authors.mjs --update-authors`.

Report vulnerabilities privately, as described in the
[security policy](https://github.com/openql-org/geozx/blob/main/SECURITY.md).

## Formal verification

The optional [Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md)
of the repository independently checks selected mathematical identities and reports its
assumptions. Run `python3 scripts/check_formal.py` there with the pinned Lean toolchain
installed.
These proofs complement Rust tests; they do not certify the Rust implementation
or every diagram algorithm. Lean is not a Rust runtime or build dependency.
