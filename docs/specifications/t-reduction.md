<!--
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026 OpenQL Project
-->

# Third-order T reduction

`reduce_t_count` lowers the number of non-Clifford phases inside blocks of CNOT and
Z-phase gates, beyond merging equal parities. H and X-phase gates separate blocks. Gates
first move past gates on other wires, so only barriers on shared wires matter.

## Identity

A block maps |x> to exp(i pi f(x)) |Ax>, where f is a sum of phases on parities of x.
With all phases multiples of 1/4 and weights w_j = 4 phase_j,

```text
4 f(x) = sum_a l_a x_a - 2 sum_(a<b) q_ab x_a x_b + 4 sum_(a<b<c) c_abc x_a x_b x_c (mod 8)
```

where l, q, and c add the weights of the parities that contain the given wires. The cubic
part depends only on the odd weights modulo two. Two sets of parities with equal c, q, and
l modulo two therefore differ by a Clifford phase, which is computed exactly from l and q
and added as phases on one or two wires.

Let the columns of A be the parities with odd weight. For a direction z and a selection y
of columns, the search adds z to the selected columns, and appends z if |y| is odd. In
coordinates where z is a unit vector e_p, this keeps the cubic part if every product of
rows b, c != p, including b = c, has even overlap with y. If z is the sum of two columns
and y selects one of them, they become equal and cancel. The search repeats this until no
pair or single column can be removed.

A finished search leaves at most n(n+1)/2 + 1 odd parities for a block of rank n: more
columns would leave a nonconstant y orthogonal to all products of two rows. The result is
not a proven minimum. Phases that are not multiples of 1/4 are kept.

## Result

A block is replaced only if its cost decreases, ordered by non-Clifford phases, CNOT gates,
and all gates. CNOT counts can grow if the phase count drops. New blocks are synthesized by
splitting the parities recursively and sharing CNOT gates, followed by the linear map.

`max_work`, by default 100000000, bounds search, synthesis, and comparison over all blocks. If
it is exhausted, unfinished blocks stay unchanged, the result is still exact, and `complete` is
false. Program limits are inclusive and return ProgramLimit.

By default, every new block is checked against its source without using the search: both
gate lists are converted to a linear map and polynomial coefficients, which must agree.
This needs no matrices, so it applies to any width. A difference returns SemanticMismatch.

`Level::ThirdOrder` applies the same search to all spiders and gadgets of a diagram.
Simplified circuits often lose their circuit form at this level, and extraction can then
return ExtractionStalled. `check_equivalence` uses it when Full simplification leaves
non-Clifford phases.

## Validation

T gates on all 15 nonzero parities of four wires form the identity, because every nonzero
input has odd overlap with eight of them; the search reaches zero phases. Random blocks are
compared with states computed from gate definitions, counts with the bound above, and the
polynomial comparison with values on all inputs. This module has no Lean proofs.
