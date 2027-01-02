/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-/
import GeoZX.PhaseGadget
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Sums behind the rules of docs/specifications/zh.md, over any commutative ring, and lower
bounds of ranks by reduction to a residue field. A product `m` of variables is one bit here.
-/

open Finset Matrix

namespace GeoZX.ZX

section Rules

variable {R : Type*} [CommRing R]

/-- An H-box whose legs have the product `m`. -/
def hBox (a : R) (m : Bit) : R := if m = 0 then 1 else a

/-- **Box fusion.** `H(-1)` joined to `H(a)` through a two-legged `H(-1)` is `2 H(a)` on all
other legs, for legs with products `m` and `k`. -/
theorem box_fusion (a : R) (m k : Bit) :
    ∑ u : Bit, ∑ v : Bit, hBox (-1) (m * u) * hBox (-1) (u * v) * hBox a (v * k) =
      2 * hBox a (m * k) := by
  have s (f : Bit → R) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f
  simp only [s]
  rcases bit_cases m with rfl | rfl <;> rcases bit_cases k with rfl | rfl <;>
    simp [hBox] <;> ring

/-- **Hyperpivot.** The sum over `y` keeps only `z = m1 xor ... xor mk`. -/
theorem hyperpivot_sum {ι : Type*} (S : Finset ι) (m : ι → Bit) (z : Bit) :
    ∑ y : Bit, hBox (-1 : R) (y * z) * ∏ i ∈ S, hBox (-1 : R) (y * m i) =
      if z = parity S m then 2 else 0 := by
  have s (f : Bit → R) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f
  have p : ∏ i ∈ S, hBox (-1 : R) (m i) = hBox (-1) (parity S m) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [hBox, parity]
    | insert a S ha ih =>
      have e : parity (insert a S) m = m a + parity S m := Finset.sum_insert ha
      have two : (1 + 1 : Bit) = 0 := rfl
      rw [Finset.prod_insert ha, ih, e]
      rcases bit_cases (m a) with h | h <;> rcases bit_cases (parity S m) with k | k <;>
        simp [h, k, hBox, two]
  simp only [s, zero_mul, one_mul, p]
  rcases bit_cases z with rfl | rfl <;> rcases bit_cases (parity S m) with k | k <;>
    simp [k, hBox] <;> ring

/-- **Local complementation** for `a^2 = -1`: the sum over `y` leaves `-a` on the parity. -/
theorem complement_sum {ι : Type*} (S : Finset ι) (m : ι → Bit) {a : R} (h : a * a = -1) :
    ∑ y : Bit, hBox a y * hBox (-1) (y * parity S m) = (1 + a) * hBox (-a) (parity S m) := by
  have s (f : Bit → R) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f
  rcases bit_cases (parity S m) with k | k <;> simp [s, k, hBox]
  linear_combination h

/-- **Parity polynomial**: `xor of S = Σ (-2)^(|T|-1) Π T` over nonempty subsets `T`. -/
theorem parity_polynomial {ι : Type*} [DecidableEq ι] (S : Finset ι) (m : ι → Bit) :
    ((parity S m).val : ℤ) =
      ∑ T ∈ S.powerset.erase ∅, (-2) ^ (T.card - 1) * ((∏ i ∈ T, m i).val : ℤ) := by
  have v1 : (1 : Bit).val = 1 := rfl
  have mul : ∀ x y : Bit, ((x * y).val : ℤ) = x.val * y.val := by decide
  have xor : ∀ x y : Bit, (1 : ℤ) - 2 * (x + y).val = (1 - 2 * x.val) * (1 - 2 * y.val) := by
    decide
  have prod (T : Finset ι) : ((∏ i ∈ T, m i).val : ℤ) = ∏ i ∈ T, ((m i).val : ℤ) := by
    induction T using Finset.induction_on with
    | empty => simp [v1]
    | insert a T ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul, ih]
  have signs : (1 : ℤ) - 2 * (parity S m).val = ∏ i ∈ S, (1 + -2 * ((m i).val : ℤ)) := by
    induction S using Finset.induction_on with
    | empty => simp [parity]
    | insert a S ha ih =>
      have e : parity (insert a S) m = m a + parity S m := Finset.sum_insert ha
      rw [e, xor, ih, Finset.prod_insert ha]
      ring
  rw [Finset.prod_one_add, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset S),
    Finset.prod_empty] at signs
  have terms : ∑ T ∈ S.powerset.erase ∅, ∏ i ∈ T, (-2 * ((m i).val : ℤ)) =
      -2 * ∑ T ∈ S.powerset.erase ∅, (-2) ^ (T.card - 1) * ((∏ i ∈ T, m i).val : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have pos : 0 < T.card := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1
      (Finset.ne_of_mem_erase hT))
    rw [Finset.prod_mul_distrib, Finset.prod_const, prod, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel pos]
  rw [terms] at signs
  linarith

/-- A unit on a parity is a product of boxes on products of variables. -/
theorem parity_boxes {ι : Type*} [DecidableEq ι] (S : Finset ι) (m : ι → Bit) (a : Rˣ) :
    a ^ ((parity S m).val : ℤ) =
      ∏ T ∈ S.powerset.erase ∅, (a ^ ((-2 : ℤ) ^ (T.card - 1))) ^ ((∏ i ∈ T, m i).val : ℤ) := by
  rw [parity_polynomial]
  generalize S.powerset.erase ∅ = U
  induction U using Finset.induction_on with
  | empty => simp
  | insert T U hT ih => rw [Finset.sum_insert hT, Finset.prod_insert hT, zpow_add, ih, zpow_mul]

/-- For `a^(2^s) = 1`, the boxes on more than `s` factors disappear. -/
theorem parity_box_trivial {a : Rˣ} {s : ℕ} (h : a ^ 2 ^ s = 1) {k : ℕ} (hk : s < k) :
    a ^ ((-2 : ℤ) ^ (k - 1)) = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = s + j + 1 := ⟨k - s - 1, by omega⟩
  have e : (-2 : ℤ) ^ (s + j + 1 - 1) = ((2 ^ s : ℕ) : ℤ) * ((-1) ^ s * (-2) ^ j) := by
    rw [Nat.add_sub_cancel, pow_add, neg_pow 2 s]
    push_cast
    ring
  rw [e, zpow_mul, zpow_natCast, h, one_zpow]

end Rules

/-! ### Ranks over a residue field -/

section Rank

variable {A B : Type*} [Fintype A] [Fintype B]

theorem rank_submatrix_le_rank {K C D : Type*} [Field K] [Fintype C] [Fintype D]
    (M : Matrix A B K) (f : C → A) (g : D → B) : (M.submatrix f g).rank ≤ M.rank := by
  classical
  have e : M.submatrix f g =
      (1 : Matrix A A K).submatrix f id * M * (1 : Matrix B B K).submatrix id g := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem exists_independent_rows {K : Type*} [Field K] (M : Matrix A B K) :
    ∃ f : Fin M.rank → A, LinearIndependent K (M.submatrix f id).row := by
  obtain ⟨κ, a, inj, span, li⟩ := exists_linearIndependent' K M.row
  have : Finite κ := Finite.of_injective a inj
  let : Fintype κ := Fintype.ofFinite κ
  have card : Fintype.card κ = M.rank := by
    rw [← Matrix.finrank_span_range_row, ← span, finrank_span_eq_card li]
  exact ⟨a ∘ (Fintype.equivFinOfCardEq card).symm, li.comp _ (Equiv.injective _)⟩

/-- A matrix of rank `r` over a field has a nonzero minor of size `r`. -/
theorem exists_nonzero_minor {K : Type*} [Field K] (M : Matrix A B K) :
    ∃ (f : Fin M.rank → A) (g : Fin M.rank → B), (M.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_independent_rows M
  have r : (M.submatrix f id)ᵀ.rank = M.rank := by
    rw [Matrix.rank_transpose, ← Matrix.finrank_span_range_row, finrank_span_eq_card hf,
      Fintype.card_fin]
  obtain ⟨g, hg⟩ := exists_independent_rows (M.submatrix f id)ᵀ
  let c : Fin M.rank ≃ Fin (M.submatrix f id)ᵀ.rank := finCongr r.symm
  refine ⟨f, g ∘ c, ?_⟩
  have li : LinearIndependent K (M.submatrix f (g ∘ c))ᵀ.row := hg.comp c c.injective
  rw [← Matrix.det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 li)).ne_zero

omit [Fintype A] [Fintype B] in
theorem minor_map {R L : Type*} [CommRing R] [Field L] (χ : R →+* L) (M : Matrix A B R) {r : ℕ}
    (f : Fin r → A) (g : Fin r → B) :
    ((M.map χ).submatrix f g).det = χ (M.submatrix f g).det := by
  rw [RingHom.map_det]
  rfl

/-- **Reduction bound.** Reducing a matrix over a ring to any field cannot increase its rank,
compared with a field that contains the ring. -/
theorem rank_reduction_le {R K k : Type*} [CommRing R] [Field K] [Field k] (φ : R →+* k)
    (ψ : R →+* K) (inj : Function.Injective ψ) (M : Matrix A B R) :
    (M.map φ).rank ≤ (M.map ψ).rank := by
  obtain ⟨f, g, h⟩ := exists_nonzero_minor (M.map φ)
  rw [minor_map] at h
  have h' : ((M.map ψ).submatrix f g).det ≠ 0 := by
    rw [minor_map]
    intro e
    exact h (by rw [inj (e.trans ψ.map_zero.symm), φ.map_zero])
  have full := Matrix.rank_of_isUnit _
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h'))
  rw [Fintype.card_fin] at full
  exact full ▸ rank_submatrix_le_rank (M.map ψ) f g

/-- **Shared labels.** If every entry of `u` reduces to one, the diagram `Y u` has at least the
rank of its labels `Y` over the residue field. -/
theorem shared_label_bound {R K k : Type*} [CommRing R] [Field K] [Field k] (φ : R →+* k)
    (ψ : R →+* K) (inj : Function.Injective ψ) (Y u : Matrix A B R) (hu : ∀ i j, φ (u i j) = 1) :
    (Y.map φ).rank ≤ ((Matrix.of fun i j => Y i j * u i j).map ψ).rank := by
  have e : (Matrix.of fun i j => Y i j * u i j).map φ = Y.map φ := by
    ext i j
    simp [hu]
  rw [← e]
  exact rank_reduction_le φ ψ inj _

end Rank

end GeoZX.ZX
