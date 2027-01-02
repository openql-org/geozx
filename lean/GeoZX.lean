/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-/
import Std
import GeoZX.ArithmeticCurve
import GeoZX.Geometry
import GeoZX.PauliRotation
import GeoZX.PauliWeb
import GeoZX.Rewrites
import GeoZX.Stabilizer
import GeoZX.Synthesis
import GeoZX.ZH

/-!
Small kernel-checked examples with exact dyadic matrices and abstract scalars, followed by the
audit of the main theorems of all modules. `scripts/check_formal.py` compares the output of
`#print axioms` with obligations.json.
-/

namespace GeoZX

/-- Exact dyadic matrix: entry (r,c) is numerator(r,c) / 2^exponent. -/
structure Matrix where
  numerator : Fin 4 → Fin 4 → Int
  exponent : Nat

def equivalent (a b : Matrix) : Prop :=
  ∀ r c, a.numerator r c * (2 : Int)^b.exponent =
    b.numerator r c * (2 : Int)^a.exponent

/-- Composition applies b first, then a. -/
def compose (a b : Matrix) : Matrix where
  numerator r c := a.numerator r 0 * b.numerator 0 c +
    a.numerator r 1 * b.numerator 1 c +
    a.numerator r 2 * b.numerator 2 c +
    a.numerator r 3 * b.numerator 3 c
  exponent := a.exponent + b.exponent

def identity : Matrix where
  numerator r c := if r = c then 1 else 0
  exponent := 0

/-- The left bit is the control; basis order is 00,01,10,11. -/
def cx01 (i : Fin 4) : Fin 4 :=
  match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2

def cx10 (i : Fin 4) : Fin 4 :=
  match i.val with | 0 => 0 | 1 => 3 | 2 => 2 | _ => 1

def swapBits (i : Fin 4) : Fin 4 :=
  match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3

def permutation (f : Fin 4 → Fin 4) : Matrix where
  numerator r c := if r = f c then 1 else 0
  exponent := 0

/-- H tensor H has entries positive or negative 1/2, retaining full normalization. -/
def hadamardPair : Matrix where
  numerator r c := match r.val with
    | 0 => 1
    | 1 => if c.val = 0 ∨ c.val = 2 then 1 else -1
    | 2 => if c.val = 0 ∨ c.val = 1 then 1 else -1
    | _ => if c.val = 0 ∨ c.val = 3 then 1 else -1
  exponent := 1

-- Kernel-reduced finite proofs; no native_decide or external decision oracle.
/-- Two equal CNOT gates cancel. -/
theorem cnot_involution :
    equivalent (compose (permutation cx01) (permutation cx01)) identity := by
  unfold equivalent
  decide

/-- H on both wires, applied twice, is the identity with factor one. -/
theorem normalized_hadamard_involution :
    equivalent (compose hadamardPair hadamardPair) identity := by
  unfold equivalent
  decide

/-- H on both wires before and after a CNOT exchanges its control and target. -/
theorem direction_reversal :
    equivalent (compose hadamardPair (compose (permutation cx10) hadamardPair))
      (permutation cx01) := by
  unfold equivalent
  decide

/-- Three CNOT gates with alternating directions exchange two wires. -/
theorem three_cnot_swap :
    equivalent (compose (permutation cx01)
      (compose (permutation cx10) (permutation cx01))) (permutation swapBits) := by
  unfold equivalent
  decide

/-- Multiplicative assumptions only; complex scalars are not imported here. -/
structure ScalarModel (R : Type) where
  one : R
  mul : R → R → R
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  comm : ∀ x y, mul x y = mul y x

def phaseValue {R : Type} (s : ScalarModel R) (p : Bool) (z : R) : R :=
  if p then z else s.one

/-- Phases on one parity multiply. -/
theorem parity_phase_product {R : Type} (s : ScalarModel R) (p : Bool) (x y : R) :
    s.mul (phaseValue s p x) (phaseValue s p y) = phaseValue s p (s.mul x y) := by
  cases p <;> simp [phaseValue, s.one_mul]

/-- n is the normalized-edge factor of one gadget, not assumed to equal one. -/
theorem normalized_gadget_fusion {R : Type} (s : ScalarModel R)
    (p : Bool) (n x y : R) :
    s.mul (s.mul n (phaseValue s p x)) (s.mul n (phaseValue s p y)) =
    s.mul n (s.mul n (phaseValue s p (s.mul x y))) := by
  rw [s.assoc, ← s.assoc (phaseValue s p x), s.comm (phaseValue s p x) n,
    s.assoc n, parity_phase_product]

/-- Reverse order and apply a gate involution, as required by program adjoint. -/
def adjointList {G : Type} (dagger : G → G) (gates : List G) : List G :=
  gates.reverse.map dagger

/-- Taking the adjoint of a gate list twice gives the list back. -/
theorem adjoint_list_involution {G : Type} (dagger : G → G)
    (h : ∀ g, dagger (dagger g) = g) (gates : List G) :
    adjointList dagger (adjointList dagger gates) = gates := by
  simp [adjointList, List.map_reverse, List.map_map, Function.comp_def, h]

#print axioms cnot_involution
#print axioms normalized_hadamard_involution
#print axioms direction_reversal
#print axioms three_cnot_swap
#print axioms parity_phase_product
#print axioms normalized_gadget_fusion
#print axioms adjoint_list_involution
#print axioms ZX.zSpider_eq_sum
#print axioms ZX.phaseFactor_add_two_mul
#print axioms ZX.phaseFactor_mul
#print axioms ZX.Diagram.tensor_eq_sum_term
#print axioms ZX.axel_leaf_sum
#print axioms ZX.gadget_factor_fusion
#print axioms ZX.gadgetFactor_sq
#print axioms ZX.Diagram.IsGadget.disjoint
#print axioms ZX.Diagram.IsGadget.after_remove
#print axioms ZX.Diagram.fuse_isGadget
#print axioms ZX.Diagram.equal_support_fusion
#print axioms ZX.Diagram.zero_sum_cancellation
#print axioms ZX.Diagram.gadget_pair_exists
#print axioms ZX.omega_pow_four
#print axioms ZX.sqrt_two_eq
#print axioms ZX.inv_sqrt_two_eq
#print axioms ZX.cyclotomicValue_mul
#print axioms ZX.phaseFactor_quarter
#print axioms ZX.Gate.adjoint_adjoint
#print axioms ZX.Gate.adjoint_matrix
#print axioms ZX.Gate.adjoint_mul_self
#print axioms ZX.Gate.phase_matrix_periodic
#print axioms ZX.Gate.matrix_castAdd
#print axioms ZX.Gate.matrix_natAdd
#print axioms ZX.xSpider_two
#print axioms ZX.cnot_spiders
#print axioms ZX.Program.adjoint_matrix
#print axioms ZX.Program.adjoint_adjoint
#print axioms ZX.Program.compose_matrix
#print axioms ZX.Program.adjoint_compose
#print axioms ZX.Program.tensor_matrix
#print axioms ZX.Program.adjoint_tensor_matrix
#print axioms ZX.Program.adjoint_compose_self
#print axioms ZX.Program.adjoint_is_inverse_iff
#print axioms ZX.factorValue_mul
#print axioms ZX.star_factorValue
#print axioms ZX.msbIndex_lt
#print axioms ZX.msbIndex_injective
#print axioms ZX.msbIndex_split
#print axioms ZX.three_cnot_swapMap
#print axioms ZX.swap_conjugates_cnotMap
#print axioms ZX.hadamard_pair_cnot
#print axioms ZX.lowerCnot_matrix
#print axioms ZX.lowerCnot_native
#print axioms ZX.lowerSwap_matrix
#print axioms ZX.swaps_restore
#print axioms ZX.routeCnot_matrix
#print axioms ZX.routeCnot_native
#print axioms ZX.routeCnot_count
#print axioms ZX.exists_admissible
#print axioms ZX.Program.route_matrix
#print axioms ZX.Program.route_native
#print axioms ZX.Program.exists_routable
#print axioms ZX.complement_bit_sum
#print axioms ZX.pivot_bit_sum
#print axioms ZX.phaseFactor_intCast
#print axioms ZX.Diagram.edgeCount_eq
#print axioms ZX.Diagram.term_eq_signTerm
#print axioms ZX.Diagram.tensor_phase_mod_two
#print axioms ZX.Diagram.signs_toggle
#print axioms ZX.Diagram.local_complement_tensor
#print axioms ZX.Diagram.complement_factor_half
#print axioms ZX.Diagram.complement_factor_three_half
#print axioms ZX.Diagram.prod_cross
#print axioms ZX.Diagram.pivotGraph_shared
#print axioms ZX.Diagram.pivot_tensor
#print axioms ZX.Diagram.pivot_factor
#print axioms ZX.Diagram.edgeForm_add
#print axioms ZX.Diagram.resource_stabilized
#print axioms ZX.Diagram.Stabilized.measure
#print axioms ZX.Diagram.correct_measure
#print axioms ZX.Diagram.run_eq_project_zero
#print axioms ZX.Diagram.project_tensor
#print axioms ZX.Diagram.gflow_sound
#print axioms ZX.Diagram.correction_support
#print axioms ZX.Diagram.exists_order
#print axioms ZX.Diagram.gflow_exists
#print axioms ZX.Diagram.IsGFlow.isPauliFlow
#print axioms ZX.Diagram.Covariant.measure
#print axioms ZX.Diagram.Covariant.outcomes
#print axioms ZX.Diagram.even_y_count
#print axioms ZX.Diagram.specified_factor
#print axioms ZX.Diagram.pastSign_sq
#print axioms ZX.Diagram.local_angles
#print axioms ZX.Diagram.pauliCorrect_measure
#print axioms ZX.Diagram.pauliRun_eq_project_zero
#print axioms ZX.Diagram.pauli_flow_sound
#print axioms ZX.Diagram.pauli_flow_strict
#print axioms ZX.PauliRow.mul_matrix
#print axioms ZX.PauliRow.commutation
#print axioms ZX.PauliRow.adjoint_mul_self
#print axioms ZX.PauliRow.canonical_mul_self
#print axioms ZX.PauliRow.canonical_adjoint
#print axioms ZX.PauliRow.signed_matrix
#print axioms ZX.PauliRow.h_conjugation
#print axioms ZX.PauliRow.s_conjugation
#print axioms ZX.PauliRow.s_turns_conjugation
#print axioms ZX.PauliRow.x_turns_conjugation
#print axioms ZX.PauliRow.cnot_conjugation
#print axioms ZX.PauliRow.h_anti
#print axioms ZX.PauliRow.s_anti
#print axioms ZX.PauliRow.cnot_anti
#print axioms ZX.PauliRow.generatorProduct_eq
#print axioms ZX.PauliRow.pastSign_eq_row
#print axioms ZX.Tableau.Dual.separates
#print axioms ZX.Tableau.deterministic_factors
#print axioms ZX.Tableau.deterministic_value
#print axioms ZX.Tableau.deterministic_sign
#print axioms ZX.Tableau.random_value
#print axioms ZX.Tableau.certain_branch
#print axioms ZX.Tableau.Dual.postselect
#print axioms ZX.Tableau.Stabilizes.postselect
#print axioms ZX.Tableau.random_probability
#print axioms ZX.Tableau.zero_dual
#print axioms ZX.Tableau.zero_stabilizes
#print axioms ZX.Tableau.Dual.update
#print axioms ZX.Tableau.Stabilizes.update
#print axioms ZX.Tableau.density_unique
#print axioms ZX.Tableau.unitary_unique
#print axioms ZX.z_fusion
#print axioms ZX.x_fusion
#print axioms ZX.spider_identity
#print axioms ZX.hh_identity
#print axioms ZX.closed_loops
#print axioms ZX.hopf
#print axioms ZX.bialgebra
#print axioms ZX.color_change
#print axioms ZX.parallel_hadamard
#print axioms ZX.hadamard_loop
#print axioms ZX.replace_in_context
#print axioms Geometry.wireCost_append
#print axioms Geometry.wireCost_nonneg
#print axioms Geometry.wireCost_perm
#print axioms Geometry.transport_direct
#print axioms Geometry.transport_identity
#print axioms Geometry.wireCost_isometry
#print axioms Geometry.appendZeros_isometry
#print axioms Geometry.directed_self
#print axioms Geometry.directed_triangle
#print axioms Geometry.directed_combine
#print axioms Geometry.directed_context
#print axioms Geometry.distance_enclosed
#print axioms Geometry.relocation_decreases
#print axioms ZX.graph_cut_rank
#print axioms ZX.graph_state_cut_rank
#print axioms ZX.css_cut_rank
#print axioms ZX.rz_entries
#print axioms ZX.rx_entries
#print axioms ZX.u3_entries
#print axioms ZX.controlled_phase
#print axioms ZX.cz_from_cnot
#print axioms ZX.rzz_phase
#print axioms ZX.controlled_u
#print axioms ZX.parity_expansion
#print axioms ZX.many_controlled_phase
#print axioms ZX.closed_phase
#print axioms ZX.zero_state
#print axioms ZX.PhaseBlock.block_matrix
#print axioms ZX.PhaseBlock.resynthesis
#print axioms ZX.frontier_row_addition
#print axioms ZX.frontier_advance
#print axioms ZX.rotation_mul
#print axioms ZX.rotation_neg
#print axioms ZX.rotation_conjugation
#print axioms ZX.rotation_exchange
#print axioms ZX.z_rotation
#print axioms ZX.x_rotation
#print axioms ZX.Gate.pull
#print axioms ZX.pauli_rotation_form
#print axioms ZX.emit_gate
#print axioms ZX.WebDiagram.z_spider_rule
#print axioms ZX.WebDiagram.x_spider_rule
#print axioms ZX.WebDiagram.wire_rule
#print axioms ZX.WebDiagram.move_errors
#print axioms ZX.WebDiagram.Web.sound_with_errors
#print axioms ZX.WebDiagram.Web.sound
#print axioms ZX.WebDiagram.Web.region_zero
#print axioms ZX.WebDiagram.Web.syndrome_zero
#print axioms ZX.WebDiagram.detecting_region_exists
#print axioms ZX.box_fusion
#print axioms ZX.hyperpivot_sum
#print axioms ZX.complement_sum
#print axioms ZX.parity_polynomial
#print axioms ZX.parity_boxes
#print axioms ZX.parity_box_trivial
#print axioms ZX.exists_nonzero_minor
#print axioms ZX.rank_reduction_le
#print axioms ZX.shared_label_bound
#print axioms ArithmeticCurve.adjoint_pairing
#print axioms ArithmeticCurve.harmonic_iff
#print axioms ArithmeticCurve.existsUnique_harmonic
#print axioms ArithmeticCurve.accepts_iff
#print axioms ArithmeticCurve.trace_transfer_pow
#print axioms ArithmeticCurve.cardinality_eq
#print axioms ArithmeticCurve.threshold_iff
#print axioms ArithmeticCurve.threshold_numerator
#print axioms ArithmeticCurve.threshold_denominator
#print axioms ArithmeticCurve.transfer_single
#print axioms ArithmeticCurve.det_permutation
#print axioms ArithmeticCurve.det_frobenius
end GeoZX
