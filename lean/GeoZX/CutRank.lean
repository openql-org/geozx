/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-/
import GeoZX.PauliFlow
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Exact cut ranks of graph and CSS states, from docs/specifications/spectrum.md. The complex
rank of a flattening is computed from binary ranks, for every finite cut.
-/

open Finset Matrix

namespace GeoZX.ZX

/-- The matrix of a function has one independent row for each value taken. -/
theorem rank_function {A W : Type*} [Fintype A] [Fintype W] [DecidableEq W] (f : A → W) :
    (Matrix.of fun a w => if f a = w then (1 : ℂ) else 0).rank = Nat.card (Set.range f) := by
  classical
  have li : LinearIndependent ℂ fun r : Set.range f => Pi.basisFun ℂ W r.1 :=
    (Pi.basisFun ℂ W).linearIndependent.comp _ Subtype.val_injective
  have e : Set.range (Matrix.of fun a w => if f a = w then (1 : ℂ) else 0).row =
      Set.range fun r : Set.range f => Pi.basisFun ℂ W r.1 := by
    have row (a : A) : (Matrix.of fun a w => if f a = w then (1 : ℂ) else 0).row a =
        Pi.basisFun ℂ W (f a) := by
      funext w
      simp [Matrix.row, Pi.single_apply, eq_comm]
    ext v
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨⟨f a, a, rfl⟩, (row a).symm⟩
    · rintro ⟨⟨_, a, rfl⟩, rfl⟩
      exact ⟨a, row a⟩
  rw [← Matrix.finrank_span_range_row, e, finrank_span_eq_card li, Nat.card_eq_fintype_card]

/-- Characters of a binary space are orthogonal. -/
theorem character_sum {B : Type*} [Fintype B] [DecidableEq B] (u v : B → Bit) :
    ∑ b : B → Bit, sign (u ⬝ᵥ b) * sign (v ⬝ᵥ b) =
      if u = v then (2 : ℂ) ^ Fintype.card B else 0 := by
  have e (b : B → Bit) : sign (u ⬝ᵥ b) * sign (v ⬝ᵥ b) = ∏ i, sign ((u i + v i) * b i) := by
    rw [← sign_add_eq, ← add_dotProduct, dotProduct, sign_sum]
    rfl
  simp_rw [e]
  rw [← Fintype.prod_sum fun i t => sign ((u i + v i) * t)]
  split_ifs with h
  · subst h
    have two : ∀ r : Bit, r + r = 0 := by decide
    simp [two, sign_zero]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have : ∀ x y : Bit, x ≠ y → x + y = 1 := by decide
    simp [sum_bit, this _ _ hi, sign]

/-- **Graph cut rank.** Shared copies `C` split the flattening into equal blocks; local
nonzero diagonal factors do not matter. The rank is `|C| 2^rank(Γ)`. -/
theorem graph_cut_rank {C A B : Type*} [Fintype C] [DecidableEq C] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (Γ : Matrix A B Bit) (u : C × (A → Bit) → ℂ)
    (v : C × (B → Bit) → ℂ) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    (Matrix.of fun (i : C × (A → Bit)) (j : C × (B → Bit)) =>
      u i * v j * if i.1 = j.1 then sign ((i.2 ᵥ* Γ) ⬝ᵥ j.2) else 0).rank =
        Nat.card C * 2 ^ Γ.rank := by
  let f : C × (A → Bit) → C × (B → Bit) := fun i => (i.1, i.2 ᵥ* Γ)
  let F : Matrix (C × (A → Bit)) (C × (B → Bit)) ℂ :=
    Matrix.of fun i w => if f i = w then 1 else 0
  let K : Matrix (C × (B → Bit)) (C × (B → Bit)) ℂ :=
    Matrix.of fun w j => if w.1 = j.1 then sign (w.2 ⬝ᵥ j.2) else 0
  have hK : K * (((2 : ℂ) ^ Fintype.card B)⁻¹ • Kᵀ) = 1 := by
    rw [Matrix.mul_smul]
    ext w w'
    simp only [Matrix.smul_apply, Matrix.mul_apply, K, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, smul_eq_mul, Matrix.one_apply, Prod.ext_iff]
    rw [Finset.sum_eq_single w.1]
    · by_cases h : w'.1 = w.1
      · simp only [h, ite_true, true_and, character_sum]
        split_ifs <;> simp
      · simp [h, Ne.symm h]
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  have unit : IsUnit K.det := Matrix.isUnit_det_of_right_inverse hK
  have du : IsUnit (Matrix.diagonal u).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hu i
  have dv : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hv i
  have split : (Matrix.of fun (i : C × (A → Bit)) (j : C × (B → Bit)) =>
      u i * v j * if i.1 = j.1 then sign ((i.2 ᵥ* Γ) ⬝ᵥ j.2) else 0) =
        Matrix.diagonal u * (F * K) * Matrix.diagonal v := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, F, K, f, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  rw [split, Matrix.rank_mul_eq_left_of_isUnit_det _ _ dv,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ du, Matrix.rank_mul_eq_left_of_isUnit_det _ _ unit,
    rank_function]
  have range : Set.range f = Set.univ ×ˢ (LinearMap.range Γᵀ.mulVecLin : Set (B → Bit)) := by
    ext ⟨c, w⟩
    simp [f]
  rw [range, Nat.card_coe_set_eq, Set.ncard_prod, Set.ncard_univ]
  congr 1
  change Nat.card (LinearMap.range Γᵀ.mulVecLin) = _
  rw [Module.natCard_eq_pow_finrank (K := Bit), Nat.card_zmod, ← Matrix.rank_transpose Γ,
    ← Matrix.finrank_range_mulVecLin]

/-- The graph-state case: arbitrary edges inside each side, `Γ` across the cut. -/
theorem graph_state_cut_rank {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (Γ : Matrix A B Bit) (p : (A → Bit) → Bit) (q : (B → Bit) → Bit) :
    (Matrix.of fun (a : A → Bit) (b : B → Bit) =>
      sign (p a + q b + (a ᵥ* Γ) ⬝ᵥ b)).rank = 2 ^ Γ.rank := by
  have ne (b : Bit) : sign b ≠ 0 := by
    rcases bit_cases b with rfl | rfl <;> simp [sign]
  have h := graph_cut_rank (C := Unit) Γ (fun i => sign (p i.2)) (fun j => sign (q j.2))
    (fun _ => ne _) (fun _ => ne _)
  rw [Nat.card_unique, one_mul] at h
  rw [← h, ← Matrix.rank_submatrix _ (Equiv.punitProd (A → Bit)).symm
    (Equiv.punitProd (B → Bit)).symm]
  congr 1
  ext a b
  simp [sign_add_eq]

/-- **CSS cut rank.** `f` and `g` restrict the code words to the two sides and are jointly
injective, as for a full-row-rank generator. The rank is `2^(rank f + rank g - h)`. -/
theorem css_cut_rank {H A B : Type*} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (f : (H → Bit) →ₗ[Bit] (A → Bit))
    (g : (H → Bit) →ₗ[Bit] (B → Bit)) (inj : LinearMap.ker f ⊓ LinearMap.ker g = ⊥) :
    Fintype.card H ≤ Module.finrank Bit (LinearMap.range f) +
        Module.finrank Bit (LinearMap.range g) ∧
      (Matrix.of fun (a : A → Bit) (b : B → Bit) =>
        ∑ x : H → Bit, if f x = a ∧ g x = b then (1 : ℂ) else 0).rank =
          2 ^ (Module.finrank Bit (LinearMap.range f) +
            Module.finrank Bit (LinearMap.range g) - Fintype.card H) := by
  classical
  let N := LinearMap.ker f ⊔ LinearMap.ker g
  let Q := (H → Bit) ⧸ N
  let : Fintype Q := Fintype.ofFinite Q
  have entry (a : A → Bit) (b : B → Bit) :
      (∑ x : H → Bit, if f x = a ∧ g x = b then (1 : ℂ) else 0) =
        if ∃ x, f x = a ∧ g x = b then 1 else 0 := by
    split_ifs with h
    · obtain ⟨x, hx⟩ := h
      rw [Finset.sum_eq_single x, ite_eq_left hx]
      · intro y _ hy
        refine ite_eq_right fun h => hy ?_
        have : y - x ∈ LinearMap.ker f ⊓ LinearMap.ker g := by
          simp [Submodule.mem_inf, h.1, h.2, hx.1, hx.2]
        rw [inj, Submodule.mem_bot, sub_eq_zero] at this
        exact this
      · simp
    · exact Finset.sum_eq_zero fun x _ => ite_eq_right fun hx => h ⟨x, hx⟩
  have joint (x y : H → Bit) :
      (∃ z, f z = f x ∧ g z = g y) ↔ (Submodule.Quotient.mk x : Q) = Submodule.Quotient.mk y := by
    rw [Submodule.Quotient.eq, Submodule.mem_sup]
    constructor
    · rintro ⟨z, hf, hg⟩
      exact ⟨x - z, by simp [hf], z - y, by simp [hg], by abel⟩
    · rintro ⟨k, hk, l, hl, e⟩
      refine ⟨x - k, by simp [LinearMap.mem_ker.1 hk], ?_⟩
      have : x - k = y + l := by rw [sub_eq_iff_eq_add, add_assoc, add_comm l, e]; abel
      rw [this, map_add, LinearMap.mem_ker.1 hl, add_zero]
  simp only [entry]
  set M : Matrix (A → Bit) (B → Bit) ℂ :=
    Matrix.of fun a b => if ∃ x, f x = a ∧ g x = b then (1 : ℂ) else 0
  have upper : M.rank ≤ Fintype.card Q := by
    let L : Matrix (A → Bit) Q ℂ :=
      Matrix.of fun a q => if ∃ x, f x = a ∧ Submodule.Quotient.mk x = q then 1 else 0
    let R : Matrix Q (B → Bit) ℂ :=
      Matrix.of fun q b => if ∃ y, g y = b ∧ Submodule.Quotient.mk y = q then 1 else 0
    have e : M = L * R := by
      ext a b
      simp only [M, L, R, Matrix.mul_apply, Matrix.of_apply]
      by_cases ha : ∃ x, f x = a
      · obtain ⟨x, rfl⟩ := ha
        have only (q : Q) : (∃ x', f x' = f x ∧ Submodule.Quotient.mk x' = q) ↔
            Submodule.Quotient.mk x = q := by
          constructor
          · rintro ⟨x', h, rfl⟩
            exact (joint x x').1 ⟨x', h, rfl⟩
          · exact fun h => ⟨x, rfl, h⟩
        simp only [only, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        congr 1
        refine propext ⟨?_, ?_⟩
        · rintro ⟨z, h, rfl⟩
          exact ⟨z, rfl, ((joint x z).1 ⟨z, h, rfl⟩).symm⟩
        · rintro ⟨y, rfl, h⟩
          exact (joint x y).2 h.symm
      · rw [ite_eq_right fun ⟨x, h, _⟩ => ha ⟨x, h⟩]
        refine (Finset.sum_eq_zero fun q _ => ?_).symm
        rw [ite_eq_right fun ⟨x, h, _⟩ => ha ⟨x, h⟩, zero_mul]
    rw [e]
    exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
  have lower : Fintype.card Q ≤ M.rank := by
    let s : Q → (H → Bit) := Quotient.out
    have hs (q : Q) : (Submodule.Quotient.mk (s q) : Q) = q := Quotient.out_eq q
    let L : Matrix Q (A → Bit) ℂ := Matrix.of fun q a => if a = f (s q) then 1 else 0
    let R : Matrix (B → Bit) Q ℂ := Matrix.of fun b q => if b = g (s q) then 1 else 0
    have e : L * M * R = 1 := by
      have left (q : Q) (b : B → Bit) :
          (L * M) q b = if ∃ x, f x = f (s q) ∧ g x = b then 1 else 0 := by
        simp only [Matrix.mul_apply, L, M, Matrix.of_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ext q q'
      rw [Matrix.mul_apply]
      simp only [left, R, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, joint, hs, Matrix.one_apply]
    calc Fintype.card Q = (L * M * R).rank := by rw [e, Matrix.rank_one]
      _ ≤ (L * M).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := Matrix.rank_mul_le_right _ _
  have dim : Module.finrank Bit Q + Fintype.card H =
      Module.finrank Bit (LinearMap.range f) + Module.finrank Bit (LinearMap.range g) := by
    have h1 := Submodule.finrank_quotient_add_finrank N
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker f) (LinearMap.ker g)
    have h3 := LinearMap.finrank_range_add_finrank_ker f
    have h4 := LinearMap.finrank_range_add_finrank_ker g
    rw [inj, finrank_bot] at h2
    rw [Module.finrank_fintype_fun_eq_card] at h1 h3 h4
    change Module.finrank Bit Q + Module.finrank Bit N = _ at h1
    change Module.finrank Bit N + 0 = _ at h2
    omega
  refine ⟨by omega, ?_⟩
  rw [le_antisymm upper lower, Module.card_eq_pow_finrank (K := Bit) (V := Q), ZMod.card]
  congr 1
  omega

end GeoZX.ZX
