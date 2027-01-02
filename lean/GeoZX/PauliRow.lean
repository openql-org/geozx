/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-/
import GeoZX.PauliFlow
import Mathlib.Data.Matrix.Mul

/-!
Exact Pauli rows `i^p X^x Z^z`, from docs/specifications/stabilizer.md, and the graph
stabilizer products used by docs/specifications/measurement-pattern.md.

All X factors precede all Z factors. Every update is compared with complex matrices.
-/

open Finset Matrix

namespace GeoZX.ZX

/-- `i^p` for an exponent modulo four. -/
noncomputable def iPow (p : ZMod 4) : ℂ := Complex.I ^ p.val

theorem iPow_add (p q : ZMod 4) : iPow (p + q) = iPow p * iPow q := by
  rw [iPow, ZMod.val_add, ← Complex.I_pow_eq_pow_mod, pow_add, iPow, iPow]

theorem iPow_zero : iPow 0 = 1 := by simp [iPow]

/-- The exponent `2b` of a sign. -/
def double : Bit →+ ZMod 4 where
  toFun b := 2 * (b.val : ZMod 4)
  map_zero' := by decide
  map_add' := by decide

theorem iPow_double (b : Bit) : iPow (double b) = sign b := by
  rcases bit_cases b with rfl | rfl
  · simp [iPow_zero, sign]
  · have : (double 1).val = 2 := by decide
    simp [iPow, this, sign]

/-- `i^phase X^x Z^z`. -/
@[ext]
structure PauliRow (ι : Type*) where
  x : ι → Bit
  z : ι → Bit
  phase : ZMod 4

namespace PauliRow

section General

variable {ι : Type*} [Fintype ι]

/-- Row product: the crossing parity adds two to the exponent. -/
def mul (a b : PauliRow ι) : PauliRow ι where
  x := a.x + b.x
  z := a.z + b.z
  phase := a.phase + b.phase + double (a.z ⬝ᵥ b.x)

omit [Fintype ι] in
/-- The identity row. -/
def one : PauliRow ι := ⟨0, 0, 0⟩

/-- The symplectic parity: one exactly when the rows anticommute. -/
def anti (a b : PauliRow ι) : Bit := a.x ⬝ᵥ b.z + a.z ⬝ᵥ b.x

omit [Fintype ι] in
theorem bits_add_self (u : ι → Bit) : u + u = 0 := by
  have two : ∀ r : Bit, r + r = 0 := by decide
  exact funext fun i => two _

omit [Fintype ι] in
theorem bits_eq_add (a c x : ι → Bit) : a = c + x ↔ c = a + x := by
  constructor <;> rintro rfl <;> rw [add_assoc, bits_add_self, add_zero]

theorem anti_comm (a b : PauliRow ι) : a.anti b = b.anti a := by
  rw [anti, anti, dotProduct_comm a.x, dotProduct_comm a.z, add_comm]

theorem anti_self (a : PauliRow ι) : a.anti a = 0 := by
  have two : ∀ r : Bit, r + r = 0 := by decide
  rw [anti, dotProduct_comm a.x, two]

theorem mul_anti (a b c : PauliRow ι) : (a.mul b).anti c = a.anti c + b.anti c := by
  simp only [anti, mul, add_dotProduct]
  ring

/-- Number of Y factors modulo four. -/
def yCount (x z : ι → Bit) : ZMod 4 := ∑ i, ((x i * z i).val : ZMod 4)

/-- The product of I, X, `Y = iXZ` and Z on the wires. -/
def canonical (x z : ι → Bit) : PauliRow ι := ⟨x, z, yCount x z⟩

theorem double_yCount (x z : ι → Bit) : yCount x z + yCount x z = double (z ⬝ᵥ x) := by
  have e : ∀ b : Bit, ((b.val : ZMod 4)) + b.val = double b := by decide
  rw [yCount, ← Finset.sum_add_distrib, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [e, mul_comm]

variable [DecidableEq ι]

/-- Column `c` is sent to row `c + x` with coefficient `i^phase (-1)^(z . c)`. -/
noncomputable def matrix (r : PauliRow ι) : Matrix (ι → Bit) (ι → Bit) ℂ :=
  Matrix.of fun a c => if a = c + r.x then iPow r.phase * sign (r.z ⬝ᵥ c) else 0

theorem mul_matrix_apply (M : Matrix (ι → Bit) (ι → Bit) ℂ) (r : PauliRow ι)
    (a c : ι → Bit) :
    (M * r.matrix) a c = M a (c + r.x) * (iPow r.phase * sign (r.z ⬝ᵥ c)) := by
  simp [Matrix.mul_apply, matrix]

theorem matrix_mul_apply (M : Matrix (ι → Bit) (ι → Bit) ℂ) (r : PauliRow ι)
    (a c : ι → Bit) :
    (r.matrix * M) a c = iPow r.phase * sign (r.z ⬝ᵥ (a + r.x)) * M (a + r.x) c := by
  simp [Matrix.mul_apply, matrix, bits_eq_add a]

omit [DecidableEq ι] in
theorem one_matrix : (one : PauliRow ι).matrix = 1 := by
  ext a c
  simp [matrix, one, iPow_zero, sign_zero, Matrix.one_apply]

/-- The row product is the matrix product. -/
theorem mul_matrix (a b : PauliRow ι) : (a.mul b).matrix = a.matrix * b.matrix := by
  ext r c
  rw [mul_matrix_apply]
  have e : r = c + b.x + a.x ↔ r = c + (a.x + b.x) := by rw [add_assoc, add_comm b.x]
  simp only [matrix, mul, Matrix.of_apply, e, dotProduct_add, add_dotProduct, sign_add_eq,
    iPow_add, iPow_double]
  split_ifs
  · ring
  · simp

/-- Rows commute up to the sign of their symplectic parity. -/
theorem commutation (a b : PauliRow ι) :
    a.matrix * b.matrix = sign (a.anti b) • (b.matrix * a.matrix) := by
  rw [← mul_matrix, ← mul_matrix]
  ext r c
  have s := sign_mul_self (b.z ⬝ᵥ a.x)
  simp only [matrix, mul, anti, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    add_comm b.x a.x, add_comm b.z a.z, iPow_add, iPow_double, sign_add_eq,
    dotProduct_comm a.x b.z]
  split_ifs
  · linear_combination (-(iPow a.phase * iPow b.phase * sign (a.z ⬝ᵥ b.x) *
      sign ((a.z + b.z) ⬝ᵥ c))) * s
  · simp

/-- Every row is a unitary matrix. -/
theorem adjoint_mul_self (r : PauliRow ι) : r.matrixᴴ * r.matrix = 1 := by
  have u : star (iPow r.phase) * iPow r.phase = 1 := by
    rw [iPow, star_pow, ← mul_pow]
    simp
  have star_sign (b : Bit) : star (sign b) = sign b := by
    rcases bit_cases b with rfl | rfl <;> simp [sign]
  ext a c
  rw [mul_matrix_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  simp only [matrix, Matrix.of_apply, add_left_inj, eq_comm (a := c)]
  split_ifs with h
  · subst h
    rw [star_mul', star_sign]
    linear_combination (sign (r.z ⬝ᵥ a) * sign (r.z ⬝ᵥ a)) * u + sign_mul_self (r.z ⬝ᵥ a)
  · simp

/-! ### Canonical Hermitian Paulis -/

/-- Canonical Paulis square to the identity. -/
theorem canonical_mul_self (x z : ι → Bit) :
    (canonical x z).matrix * (canonical x z).matrix = 1 := by
  rw [← mul_matrix, ← one_matrix]
  congr 1
  ext1
  · exact bits_add_self x
  · exact bits_add_self z
  · change yCount x z + yCount x z + double (z ⬝ᵥ x) = 0
    rw [double_yCount, ← map_add]
    have two : ∀ r : Bit, r + r = 0 := by decide
    rw [two, map_zero]

/-- Canonical Paulis are Hermitian. -/
theorem canonical_adjoint (x z : ι → Bit) :
    (canonical x z).matrixᴴ = (canonical x z).matrix := by
  have h := congrArg (fun M => M * (canonical x z).matrix) (adjoint_mul_self (canonical x z))
  simpa [mul_assoc, canonical_mul_self] using h

omit [DecidableEq ι] in
/-- The exported sign: when the exponent minus the number of Y factors is `2s`, the row is
`(-1)^s` times its canonical Pauli. -/
theorem signed_matrix (r : PauliRow ι) (s : Bit)
    (h : r.phase = yCount r.x r.z + double s) :
    r.matrix = sign s • (canonical r.x r.z).matrix := by
  ext a c
  have entry : (canonical r.x r.z).matrix a c =
      if a = c + r.x then iPow (yCount r.x r.z) * sign (r.z ⬝ᵥ c) else 0 := rfl
  rw [Matrix.smul_apply, entry]
  simp only [matrix, Matrix.of_apply, smul_eq_mul, h, iPow_add, iPow_double]
  split_ifs
  · ring
  · simp

end General

/-! ### Clifford updates -/

section Gates

variable {n : ℕ}

/-- H swaps the local bits and records the sign of `XZ`. -/
def h (r : PauliRow (Fin n)) (q : Fin n) : PauliRow (Fin n) where
  x := Function.update r.x q (r.z q)
  z := Function.update r.z q (r.x q)
  phase := r.phase + double (r.x q * r.z q)

/-- S sends X to Y. -/
def s (r : PauliRow (Fin n)) (q : Fin n) : PauliRow (Fin n) where
  x := r.x
  z := Function.update r.z q (r.z q + r.x q)
  phase := r.phase + ((r.x q).val : ZMod 4)

/-- CNOT copies X forward and Z backward. -/
def cnot (r : PauliRow (Fin n)) (c t : Fin n) : PauliRow (Fin n) where
  x := cnotMap c t r.x
  z := cnotMap t c r.z
  phase := r.phase

theorem update_eq_add (u : Fin n → Bit) (q : Fin n) (b : Bit) :
    Function.update u q b = u + Pi.single q (u q + b) := by
  have e : ∀ x y : Bit, y = x + (x + y) := by decide
  funext j
  by_cases hj : j = q
  · subst hj
    simpa using e _ _
  · simp [hj]

theorem cnotMap_eq_add (c t : Fin n) (u : Fin n → Bit) :
    cnotMap c t u = u + Pi.single t (u c) := by
  have e : ∀ x y : Bit, x + (x + y) = y := by decide
  rw [cnotMap, update_eq_add, e]

/-- `H R = R' H`. -/
theorem h_conjugation (r : PauliRow (Fin n)) (q : Fin n) :
    onWire q hMatrix * r.matrix = (r.h q).matrix * onWire q hMatrix := by
  ext a c
  rw [mul_matrix_apply, matrix_mul_apply, onWire_apply, onWire_apply]
  have cond : (∀ j, j ≠ q → a j = (c + r.x) j) ↔ ∀ j, j ≠ q → (a + (r.h q).x) j = c j := by
    have e : ∀ x y z : Bit, x = y + z ↔ x + z = y := by decide
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    simp [h, hj, e]
  by_cases hc : ∀ j, j ≠ q → a j = (c + r.x) j
  · rw [ite_eq_left hc, ite_eq_left (cond.1 hc)]
    have key : sign (a q * (c q + r.x q)) * sign (r.z ⬝ᵥ c) =
        sign (r.x q * r.z q) * sign ((r.h q).z ⬝ᵥ (a + (r.h q).x)) *
          sign ((a q + r.z q) * c q) := by
      rw [← sign_add_eq, ← sign_add_eq, ← sign_add_eq]
      congr 1
      have hx : a + (r.h q).x = c + Pi.single q (a q + c q + r.z q) := by
        have e : ∀ x y z : Bit, x + z = y + (x + y + z) := by decide
        funext j
        by_cases hj : j = q
        · subst hj
          simpa [h] using e _ _ _
        · simpa [hj] using cond.1 hc j hj
      have hz : (r.h q).z = r.z + Pi.single q (r.z q + r.x q) := update_eq_add _ _ _
      rw [hx, hz]
      simp only [dotProduct_add, add_dotProduct, dotProduct_single, single_dotProduct,
        Pi.add_apply, Pi.single_eq_same]
      generalize r.z ⬝ᵥ c = d
      generalize a q = a', c q = c', r.x q = x', r.z q = z'
      revert d a' c' x' z'
      decide
    have hq : (a + (r.h q).x) q = a q + r.z q := by simp [h]
    rw [hq]
    simp only [hMatrix, Matrix.of_apply, hadamard_eq_sign, Pi.add_apply]
    have hp : iPow (r.h q).phase = iPow r.phase * sign (r.x q * r.z q) := by
      rw [h, iPow_add, iPow_double]
    rw [hp]
    linear_combination (iPow r.phase * (Real.sqrt 2 : ℂ)⁻¹) * key
  · rw [ite_eq_right hc, ite_eq_right fun e => hc (cond.2 e)]
    simp

theorem onWire_zMatrix (q : Fin n) (α : ℝ) :
    onWire q (zMatrix α) = Matrix.diagonal fun b => phaseFactor α (b q) := by
  ext a c
  rw [onWire_apply, zMatrix, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : a = c
  · simp [h]
  · rw [ite_eq_right h]
    by_cases h' : ∀ j, j ≠ q → a j = c j
    · rw [ite_eq_left h', ite_eq_right]
      intro e
      exact h (funext fun j => if hj : j = q then hj ▸ e else h' j hj)
    · rw [ite_eq_right h']

theorem phaseFactor_half (b : Bit) : phaseFactor (1 / 2) b = iPow (b.val : ZMod 4) := by
  rcases bit_cases b with rfl | rfl
  · simp [phaseFactor, iPow_zero]
  · have v : (((1 : Bit).val : ZMod 4)).val = 1 := by decide
    rw [phaseFactor, ite_eq_right one_ne_zero, iPow, v, pow_one]
    refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
    congr 1
    push_cast
    ring

/-- `S R = R' S` for `S = ZPhase(1/2)`. -/
theorem s_conjugation (r : PauliRow (Fin n)) (q : Fin n) :
    onWire q (zMatrix (1 / 2)) * r.matrix = (r.s q).matrix * onWire q (zMatrix (1 / 2)) := by
  ext a c
  rw [onWire_zMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [matrix, Matrix.of_apply]
  have hx : (r.s q).x = r.x := rfl
  rw [hx]
  split_ifs with ha
  · subst ha
    have e : ∀ x c : Bit, (((c + x).val : ℕ) : ZMod 4) = x.val + double (x * c) + c.val := by
      decide
    have hz : (r.s q).z ⬝ᵥ c = r.z ⬝ᵥ c + r.x q * c q := by
      have e : ∀ x y : Bit, x + (x + y) = y := by decide
      simp only [s, update_eq_add, e, add_dotProduct, single_dotProduct]
    have hp : (r.s q).phase = r.phase + ((r.x q).val : ZMod 4) := rfl
    rw [phaseFactor_half, phaseFactor_half, Pi.add_apply, e, hz, hp]
    simp only [iPow_add, iPow_double, sign_add_eq]
    ring
  · simp

/-- Repeated S updates realize every ZPhase whose angle is a multiple of one half. -/
theorem s_turns_conjugation (r : PauliRow (Fin n)) (q : Fin n) (k : ℕ) :
    onWire q (zMatrix (k / 2)) * r.matrix =
      ((fun r : PauliRow (Fin n) => r.s q)^[k] r).matrix * onWire q (zMatrix (k / 2)) := by
  induction k with
  | zero => simp [zMatrix_zero, onWire_one]
  | succ k ih =>
    have e : zMatrix ((k + 1 : ℕ) / 2) = zMatrix (1 / 2) * zMatrix (k / 2) := by
      rw [zMatrix_mul]
      congr 1
      push_cast
      ring
    rw [e, ← onWire_mul, mul_assoc, ih, ← mul_assoc, s_conjugation, mul_assoc,
      Function.iterate_succ_apply']

/-- XPhase is H, ZPhase, H. -/
theorem x_turns_conjugation (r : PauliRow (Fin n)) (q : Fin n) (k : ℕ) :
    onWire q (xMatrix (k / 2)) * r.matrix =
      (((fun r : PauliRow (Fin n) => r.s q)^[k] (r.h q)).h q).matrix *
        onWire q (xMatrix (k / 2)) := by
  rw [xMatrix, ← onWire_mul, ← onWire_mul, mul_assoc, h_conjugation, ← mul_assoc,
    mul_assoc (onWire q hMatrix), s_turns_conjugation, ← mul_assoc, h_conjugation]
  simp only [mul_assoc]

theorem cnot_dot {c t : Fin n} (d : c ≠ t) (u v : Fin n → Bit) :
    cnotMap t c u ⬝ᵥ cnotMap c t v = u ⬝ᵥ v := by
  have two : ∀ x y : Bit, x + y + y = x := by decide
  simp only [cnotMap_eq_add, dotProduct_add, add_dotProduct, dotProduct_single, single_dotProduct,
    Pi.single_eq_of_ne d.symm, add_zero, Pi.add_apply]
  exact two _ _

/-- `CNOT R = R' CNOT`. -/
theorem cnot_conjugation (r : PauliRow (Fin n)) {c t : Fin n} (d : c ≠ t) :
    cnotMatrix c t * r.matrix = (r.cnot c t).matrix * cnotMatrix c t := by
  ext a b
  have add (u v : Fin n → Bit) : cnotMap c t (u + v) = cnotMap c t u + cnotMap c t v := by
    simp only [cnotMap_eq_add, Pi.add_apply, Pi.single_add]
    abel
  rw [mul_matrix_apply, matrix_mul_apply]
  simp only [cnotMatrix, Matrix.of_apply, cnot, add]
  have e : a = cnotMap c t b + cnotMap c t r.x ↔ a + cnotMap c t r.x = cnotMap c t b := by
    rw [bits_eq_add, eq_comm]
  by_cases h : a + cnotMap c t r.x = cnotMap c t b
  · rw [ite_eq_left (e.2 h), ite_eq_left h, h, cnot_dot d]
    ring
  · rw [ite_eq_right fun h' => h (e.1 h'), ite_eq_right h]
    simp

/-- H preserves commutation parities. -/
theorem h_anti (a b : PauliRow (Fin n)) (q : Fin n) : (a.h q).anti (b.h q) = a.anti b := by
  simp only [anti, h, update_eq_add, dotProduct_add, add_dotProduct, dotProduct_single,
    single_dotProduct, Pi.add_apply, Pi.single_eq_same]
  generalize a.x ⬝ᵥ b.z = d, a.z ⬝ᵥ b.x = d'
  generalize a.x q = p, a.z q = p', b.x q = r, b.z q = r'
  revert d d' p p' r r'
  decide

/-- S preserves commutation parities. -/
theorem s_anti (a b : PauliRow (Fin n)) (q : Fin n) : (a.s q).anti (b.s q) = a.anti b := by
  simp only [anti, s, update_eq_add, dotProduct_add, add_dotProduct, dotProduct_single,
    single_dotProduct]
  generalize a.x ⬝ᵥ b.z = d, a.z ⬝ᵥ b.x = d'
  generalize a.x q = p, a.z q = p', b.x q = r, b.z q = r'
  revert d d' p p' r r'
  decide

/-- CNOT preserves commutation parities. -/
theorem cnot_anti (a b : PauliRow (Fin n)) {c t : Fin n} (d : c ≠ t) :
    (a.cnot c t).anti (b.cnot c t) = a.anti b := by
  simp only [anti, cnot, cnot_dot d]
  rw [dotProduct_comm, cnot_dot d, dotProduct_comm]

end Gates

/-! ### Products of graph generators -/

section Graph

open Diagram

attribute [local instance 2000] LinearOrder.toDecidableEq
attribute [local instance] adjDecidable

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- `X_v` and Z on the neighbors of `v`. -/
noncomputable def generator (G : SimpleGraph V) (v : V) : PauliRow V where
  x := indicator {v}
  z w := if G.Adj w v then 1 else 0
  phase := 0

/-- Multiply the generators in list order, starting from the identity. -/
noncomputable def generatorProduct (G : SimpleGraph V) (l : List V) : PauliRow V :=
  l.foldl (fun r v => r.mul (generator G v)) one

theorem indicator_oddNeighborhood (G : SimpleGraph V) (S : Finset V) (w : V) :
    indicator (oddNeighborhood G S) w = ∑ v ∈ S, if G.Adj w v then 1 else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one, natCast_bit]
  simp [indicator, oddNeighborhood]

/-- The generator product over a correction set: X on the set, Z on its odd neighborhood and
the sign of the edges inside the set. -/
theorem generatorProduct_eq (G : SimpleGraph V) (l : List V) (nodup : l.Nodup) :
    generatorProduct G l = ⟨indicator l.toFinset, indicator (oddNeighborhood G l.toFinset),
      double (edgeForm G (indicator l.toFinset))⟩ := by
  induction l using List.reverseRecOn with
  | nil =>
    have z : indicator (∅ : Finset V) = 0 := by funext; simp [indicator]
    have o : indicator (oddNeighborhood G (∅ : Finset V)) = 0 := by
      funext w
      rw [indicator_oddNeighborhood]
      simp
    have e : edgeForm G (0 : V → Bit) = 0 := by simp [edgeForm]
    simp [generatorProduct, one, z, o, e]
  | append_singleton l v ih =>
    rw [List.nodup_append] at nodup
    have hv : v ∉ l.toFinset := fun h =>
      nodup.2.2 v (List.mem_toFinset.1 h) v (by simp) rfl
    have ins : (l ++ [v]).toFinset = insert v l.toFinset := by
      ext w
      simp
    have ix : indicator (insert v l.toFinset) = indicator {v} + indicator l.toFinset := by
      funext w
      by_cases h : w = v
      · subst h
        simp [indicator, List.mem_toFinset.not.1 hv]
      · simp [indicator, h]
    have single : edgeForm G (indicator {v}) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases h : a < b
      · have : a ≠ v ∨ b ≠ v := by
          by_contra hn
          push Not at hn
          exact h.ne (hn.1.trans hn.2.symm)
        rcases this with h' | h' <;> simp [indicator, h']
      · simp [h]
    have form : edgeForm G (indicator (insert v l.toFinset)) =
        edgeForm G (indicator l.toFinset) + indicator (oddNeighborhood G l.toFinset) v := by
      rw [ix, edgeForm_add, single, zero_add]
      simp [indicator]
    have step : generatorProduct G (l ++ [v]) =
        (generatorProduct G l).mul (generator G v) := by
      simp [generatorProduct]
    rw [step, ih nodup.1, ins]
    ext1
    · rw [ix, add_comm]
      rfl
    · funext w
      change indicator (oddNeighborhood G l.toFinset) w + (if G.Adj w v then 1 else 0) =
        indicator (oddNeighborhood G (insert v l.toFinset)) w
      rw [indicator_oddNeighborhood G (insert v l.toFinset), Finset.sum_insert hv,
        ← indicator_oddNeighborhood, add_comm]
    · rw [form, map_add]
      change _ + 0 + double (indicator _ ⬝ᵥ indicator {v}) = _
      have : indicator (oddNeighborhood G l.toFinset) ⬝ᵥ indicator {v} =
          indicator (oddNeighborhood G l.toFinset) v := by
        simp [dotProduct, indicator]
      rw [this, add_zero]

theorem yCount_indicator (S T : Finset V) :
    yCount (indicator S) (indicator T) = ((S ∩ T).card : ZMod 4) := by
  have e (i : V) : (((indicator S i * indicator T i).val : ℕ) : ZMod 4) =
      if i ∈ S ∩ T then 1 else 0 := by
    have v : (1 : Bit).val = 1 := rfl
    by_cases h : i ∈ S <;> by_cases h' : i ∈ T <;> simp [indicator, h, h', v]
  simp only [yCount, e]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem iPow_neg_natCast (k : ℕ) : iPow (-(k : ZMod 4)) = (-Complex.I) ^ k := by
  have one : iPow (-1) = -Complex.I := by
    have : (-1 : ZMod 4).val = 3 := by decide
    rw [iPow, this, pow_succ, Complex.I_sq]
    ring
  induction k with
  | zero => simp [iPow_zero]
  | succ k ih => rw [Nat.cast_succ, neg_add, iPow_add, ih, one, pow_succ]

/-- The restricted sign of the Pauli-flow theorem is the canonical sign of the generator
product times the eigenvalues of its measured factors. -/
theorem pastSign_eq_row {m n : ℕ} (D : Diagram V m n) (l : List V) (nodup : l.Nodup)
    (P : Finset V) :
    pastSign D l.toFinset P =
      iPow ((generatorProduct D.graph l).phase -
          yCount (generatorProduct D.graph l).x (generatorProduct D.graph l).z) *
        ∏ w ∈ P, if (generatorProduct D.graph l).x w = 1 then
          (if (generatorProduct D.graph l).z w = 1 then Complex.I * root (D.phase w)
            else root (D.phase w)) else 1 := by
  have m (S : Finset V) (w : V) : indicator S w = 1 ↔ w ∈ S := by
    by_cases h : w ∈ S <;> simp [indicator, h]
  rw [generatorProduct_eq D.graph l nodup, sub_eq_add_neg, iPow_add, iPow_double,
    yCount_indicator, iPow_neg_natCast, pastSign]
  simp only [m]

end Graph

end PauliRow

end GeoZX.ZX
