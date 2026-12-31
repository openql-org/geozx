<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Focused XY generalized flow

`gflow::find_gflow(&GraphLike, limits)` searches the underlying open graph of Z
spiders and H edges. I and O are the distinct spiders attached to ordered input
and output boundaries. Boundary nodes themselves are not measured vertices.
Phases and graph scalars do not change this structural property.

A GFlowCertificate contains output-first layers and a correction set g(u) for
every nonoutput u. Outputs have layer zero. All vertices appear exactly once;
other layers are nonempty. Every correction is in V minus I and has a strictly
smaller layer than u. Its odd neighborhood satisfies

```text
Odd(g(u)) intersect (V minus O) = {u}.
```

These are focused XY-flow conditions. The notion and its relation to extraction are described
in
[Measurement-based quantum computation, section 9.2](https://zxcalc.github.io/book/html/main_htmlch9.html).
Pauli flow and other measurement planes have a separate [labelled flow API](pauli-flow.md).
Ground/classical generators are not implemented by this API.

Search processes vertices backwards from O. For each remaining target it solves
A*x=e_target over GF(2), where A connects remaining vertices to processed
noninputs. One augmented elimination solves all unit right-hand sides in a
layer. Previously computed corrections focus the new solutions by symmetric
difference. Output is Found(certificate) or NoFlow { blocked }. NoFlow describes
this XY-flow domain; it does not prove nonunitarity or exclude other extraction
techniques. Disconnected scalar components can prevent flow even when their
tensor is only a scalar multiple of an extractable map.

`validate_gflow` checks a supplied certificate by direct adjacency parity and
layer/domain checks. It does not rerun Gaussian elimination. Public certificate
fields allow inspection, serialization, and independent corruption tests.
GFlowLimits defaults to 256 spider vertices and 100000000 work units; adjacency
construction (including a shared bounded dense open-graph view), augmented
allocation/elimination, focusing and validation are
bounded. Budget failure returns GFlowLimit, never NoFlow. Finder validation uses
a separate budget of the same size.

`extraction::extract_certified` requires a square interface and returns both the
extracted circuit and a checked flow certificate. Missing XY flow returns NoGFlow;
rectangular input returns BoundaryTypeMismatch. The usual extraction gate, work,
coefficient and matrix-verification limits still apply. A structural certificate
does not replace exact matrix checking or prove an optimizer's gate count optimal.

Tests exhaustively compare the finder with correction-subset enumeration on small
open graphs, check certificates separately, corrupt witnesses, and check extracted
matrices for the smaller cases. Rectangular preparation flow is supported by the
finder but is not claimed as square circuit extraction.

The [Lean workspace](https://github.com/openql-org/geozx/blob/main/lean/README.md) proves that
a certificate with these conditions makes every corrected branch of the measurement pattern
equal to the source tensor, including the scalar. It does not prove the search, its
completeness, or circuit extraction.
