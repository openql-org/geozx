/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2027 OpenQL Project
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
Finite models from docs/specifications/arithmetic-curve.md: harmonic vectors, the elimination
that certifies semidefinite forms, transfer matrices and cardinalities of action groupoids, and
the exact comparison of an error with a power of two.
-/

open Finset Matrix

namespace GeoZX.ArithmeticCurve

section Harmonic

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- A symmetric positive definite matrix. -/
structure IsMetric (G : Matrix B B K) : Prop where
  symm : Gᵀ = G
  pos : ∀ x : B → K, x ≠ 0 → 0 < x ⬝ᵥ G *ᵥ x

omit [IsStrictOrderedRing K] [DecidableEq B] in
theorem IsMetric.nonneg {G : Matrix B B K} (h : IsMetric G) (x : B → K) :
    0 ≤ x ⬝ᵥ G *ᵥ x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (h.pos x hx).le

omit [IsStrictOrderedRing K] [DecidableEq B] in
theorem IsMetric.eq_zero {G : Matrix B B K} (h : IsMetric G) {x : B → K}
    (hx : x ⬝ᵥ G *ᵥ x = 0) : x = 0 := by
  by_contra hne
  exact (h.pos x hne).ne' hx

omit [IsStrictOrderedRing K] in
theorem IsMetric.isUnit_det {G : Matrix B B K} (h : IsMetric G) : IsUnit G.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  exact hv (h.eq_zero (by rw [hv0, dotProduct_zero]))

/-- The adjoint of a matrix for metrics on its source and target. -/
noncomputable def adjoint (G : Matrix A A K) (H : Matrix B B K) (d : Matrix B A K) :
    Matrix A B K :=
  G⁻¹ * (dᵀ * H)

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq B] in
/-- The defining property of the adjoint. -/
theorem adjoint_pairing {G : Matrix A A K} (hG : IsUnit G.det) (H : Matrix B B K)
    (d : Matrix B A K) (x : A → K) (y : B → K) :
    x ⬝ᵥ G *ᵥ (adjoint G H d *ᵥ y) = (d *ᵥ x) ⬝ᵥ H *ᵥ y := by
  rw [mulVec_mulVec, adjoint, Matrix.mul_nonsing_inv_cancel_left _ _ hG, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]

/-- The Laplacian in the middle of A -> B -> C. Empty A or C give the ends of a complex. -/
noncomputable def laplacian (GA : Matrix A A K) (GB : Matrix B B K) (GC : Matrix C C K)
    (d₀ : Matrix B A K) (d₁ : Matrix C B K) : Matrix B B K :=
  d₀ * adjoint GA GB d₀ + adjoint GB GC d₁ * d₁

omit [IsStrictOrderedRing K] [DecidableEq B] in
theorem pairing_comm {G : Matrix B B K} (h : IsMetric G) (x y : B → K) :
    x ⬝ᵥ G *ᵥ y = y ⬝ᵥ G *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.symm, dotProduct_comm]

variable {GA : Matrix A A K} {GB : Matrix B B K} {GC : Matrix C C K}
variable {d₀ : Matrix B A K} {d₁ : Matrix C B K}

omit [IsStrictOrderedRing K] [DecidableEq C] in
/-- Pairing x with its image gives the squared lengths of d x and d* x. -/
theorem laplacian_pairing (hA : IsMetric GA) (hB : IsMetric GB) (x : B → K) :
    x ⬝ᵥ GB *ᵥ (laplacian GA GB GC d₀ d₁ *ᵥ x) =
      (adjoint GA GB d₀ *ᵥ x) ⬝ᵥ GA *ᵥ (adjoint GA GB d₀ *ᵥ x) +
        (d₁ *ᵥ x) ⬝ᵥ GC *ᵥ (d₁ *ᵥ x) := by
  rw [laplacian, add_mulVec, mulVec_add, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
    adjoint_pairing hB.isUnit_det, pairing_comm hB, ← adjoint_pairing hA.isUnit_det]

omit [DecidableEq C] in
/-- The kernel of the Laplacian consists of the vectors with d x = 0 and d* x = 0. -/
theorem harmonic_iff (hA : IsMetric GA) (hB : IsMetric GB) (hC : IsMetric GC) (x : B → K) :
    laplacian GA GB GC d₀ d₁ *ᵥ x = 0 ↔ d₁ *ᵥ x = 0 ∧ adjoint GA GB d₀ *ᵥ x = 0 := by
  constructor
  · intro h
    have p := laplacian_pairing (GC := GC) (d₀ := d₀) (d₁ := d₁) hA hB x
    rw [h, mulVec_zero, dotProduct_zero] at p
    have a := hA.nonneg (adjoint GA GB d₀ *ᵥ x)
    have c := hC.nonneg (d₁ *ᵥ x)
    exact ⟨hC.eq_zero (by linarith), hA.eq_zero (by linarith)⟩
  · rintro ⟨h₁, h₀⟩
    rw [laplacian, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h₁, h₀]
    simp

omit [IsStrictOrderedRing K] [DecidableEq B] in
/-- Every vector is the sum of one with d* k = 0 and one in the image of d. -/
theorem exists_decomposition (hA : IsMetric GA) (hB : IsMetric GB) (d₀ : Matrix B A K)
    (x : B → K) : ∃ k a, adjoint GA GB d₀ *ᵥ k = 0 ∧ x = k + d₀ *ᵥ a := by
  let T : (B → K) →ₗ[K] (B → K) := (d₀ * adjoint GA GB d₀).mulVecLin
  have hT (y) : T y = d₀ *ᵥ (adjoint GA GB d₀ *ᵥ y) := by simp [T]
  have key (y : B → K) (hy : T y = 0) : adjoint GA GB d₀ *ᵥ y = 0 := by
    apply hA.eq_zero
    rw [adjoint_pairing hA.isUnit_det, ← hT, hy, zero_dotProduct]
  have disjoint : Disjoint (LinearMap.ker T) (LinearMap.range T) := by
    rw [Submodule.disjoint_def]
    rintro _ h ⟨y, rfl⟩
    have h0 := key _ (LinearMap.mem_ker.mp h)
    apply hB.eq_zero
    nth_rewrite 1 [hT y]
    rw [← adjoint_pairing hA.isUnit_det, h0, mulVec_zero, dotProduct_zero]
  have top : LinearMap.ker T ⊔ LinearMap.range T = ⊤ := by
    apply Submodule.eq_top_of_disjoint _ _ _ disjoint
    rw [add_comm, LinearMap.finrank_range_add_finrank_ker]
  obtain ⟨k, hk, _, ⟨y, rfl⟩, h⟩ := Submodule.mem_sup.mp (top ▸ Submodule.mem_top (x := x))
  exact ⟨k, adjoint GA GB d₀ *ᵥ y, key k (LinearMap.mem_ker.mp hk), by rw [← hT, h]⟩

omit [DecidableEq C] in
/-- Every cohomology class contains exactly one harmonic vector. -/
theorem existsUnique_harmonic (hA : IsMetric GA) (hB : IsMetric GB) (hC : IsMetric GC)
    (hd : d₁ * d₀ = 0) (x : B → K) (hx : d₁ *ᵥ x = 0) :
    ∃! h, laplacian GA GB GC d₀ d₁ *ᵥ h = 0 ∧ ∃ a, x = h + d₀ *ᵥ a := by
  have exact_closed (a : A → K) : d₁ *ᵥ (d₀ *ᵥ a) = 0 := by
    rw [mulVec_mulVec, hd, zero_mulVec]
  obtain ⟨k, a, hk, rfl⟩ := exists_decomposition hA hB d₀ x
  have closed : d₁ *ᵥ k = 0 := by
    rwa [mulVec_add, exact_closed, add_zero] at hx
  refine ⟨k, ⟨(harmonic_iff hA hB hC k).mpr ⟨closed, hk⟩, a, rfl⟩, ?_⟩
  rintro h ⟨hh, b, hb⟩
  have h0 := ((harmonic_iff hA hB hC h).mp hh).2
  have difference : h - k = d₀ *ᵥ (a - b) := by
    rw [mulVec_sub, sub_eq_sub_iff_add_eq_add, ← hb, add_comm]
  apply sub_eq_zero.mp
  apply hB.eq_zero
  nth_rewrite 1 [difference]
  rw [← adjoint_pairing hA.isUnit_det, mulVec_sub, h0, hk, sub_zero, mulVec_zero,
    dotProduct_zero]

end Harmonic

section Elimination

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The remaining entries after elimination with the first row. For a zero pivot, zero is used
as its inverse and the entries do not change. -/
def remainder {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  fun i j => M i.succ j.succ - M i.succ 0 * (M 0 0)⁻¹ * M 0 j.succ

/-- The test: a pivot is positive, or it is zero together with the rest of its row. -/
def Accepts : (n : ℕ) → Matrix (Fin n) (Fin n) K → Prop
  | 0, _ => True
  | n + 1, M => (0 < M 0 0 ∨ M 0 0 = 0 ∧ ∀ j : Fin n, M 0 j.succ = 0) ∧ Accepts n (remainder M)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The value of a form, separated into the first coordinate and the others. -/
theorem form_cons {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hM : Mᵀ = M) (t : K)
    (x : Fin n → K) : vecCons t x ⬝ᵥ M *ᵥ vecCons t x =
      M 0 0 * t ^ 2 + 2 * t * ∑ j, M 0 j.succ * x j +
        ∑ i, ∑ j, x i * M i.succ j.succ * x j := by
  have symm (i : Fin n) : M i.succ 0 = M 0 i.succ := congrFun₂ hM 0 i.succ
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, cons_val_zero, cons_val_succ, symm, mul_add,
    sum_add_distrib, mul_sum]
  have e : ∑ i, x i * (M 0 i.succ * t) = ∑ i, t * (M 0 i.succ * x i) :=
    sum_congr rfl fun i _ => by ring
  have f : ∑ i, 2 * t * (M 0 i.succ * x i) = 2 * ∑ i, t * (M 0 i.succ * x i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have g : ∑ i, ∑ j, x i * (M i.succ j.succ * x j) = ∑ i, ∑ j, x i * M i.succ j.succ * x j :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e, f, g]
  ring

/-- The form of the remaining entries. -/
theorem form_remainder {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hM : Mᵀ = M)
    (x : Fin n → K) : x ⬝ᵥ remainder M *ᵥ x =
      ∑ i, ∑ j, x i * M i.succ j.succ * x j - (M 0 0)⁻¹ * (∑ j, M 0 j.succ * x j) ^ 2 := by
  have symm (i : Fin n) : M i.succ 0 = M 0 i.succ := congrFun₂ hM 0 i.succ
  rw [sq, sum_mul_sum, mul_sum, ← sum_sub_distrib]
  simp only [dotProduct, mulVec, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [remainder, symm]
  ring

/-- Elimination accepts a symmetric matrix exactly if its form takes no negative value. -/
theorem accepts_iff : (n : ℕ) → (M : Matrix (Fin n) (Fin n) K) → Mᵀ = M →
    (Accepts n M ↔ ∀ x, 0 ≤ x ⬝ᵥ M *ᵥ x)
  | 0, M, _ => by simp [Accepts]
  | n + 1, M, hM => by
    have symm : (remainder M)ᵀ = remainder M := by
      ext i j
      have h (i j) : M i j = M j i := congrFun₂ hM j i
      rw [transpose_apply, remainder, remainder, h j.succ i.succ, h j.succ 0, h 0 i.succ]
      ring
    rw [Accepts, accepts_iff n _ symm]
    constructor
    · rintro ⟨pivot, rest⟩ v
      obtain ⟨t, x, rfl⟩ : ∃ t x, v = vecCons t x := ⟨v 0, vecTail v, (cons_head_tail v).symm⟩
      have r := rest x
      rw [form_remainder hM] at r
      rw [form_cons hM]
      rcases pivot with h | ⟨h, row⟩
      · have square : M 0 0 * (t + (M 0 0)⁻¹ * ∑ j, M 0 j.succ * x j) ^ 2 =
            M 0 0 * t ^ 2 + 2 * t * ∑ j, M 0 j.succ * x j +
              (M 0 0)⁻¹ * (∑ j, M 0 j.succ * x j) ^ 2 := by
          field_simp
          ring
        have := mul_nonneg h.le (sq_nonneg (t + (M 0 0)⁻¹ * ∑ j, M 0 j.succ * x j))
        linarith
      · simpa [h, row] using r
    · intro nonneg
      have value (t x) := form_cons hM t x ▸ nonneg (vecCons t x)
      have diagonal : 0 ≤ M 0 0 := by simpa using value 1 0
      have row (h : M 0 0 = 0) (j : Fin n) : M 0 j.succ = 0 := by
        by_contra hj
        have v := value (-(M j.succ j.succ + 1) / (2 * M 0 j.succ)) (Pi.single j 1)
        simp only [h, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul,
          sum_ite_eq', mem_univ, ite_true, zero_add] at v
        have cancel : 2 * (-(M j.succ j.succ + 1) / (2 * M 0 j.succ)) * M 0 j.succ =
            -(M j.succ j.succ + 1) := by
          field_simp
        rw [cancel] at v
        linarith
      refine ⟨diagonal.lt_or_eq.imp id fun h => ⟨h.symm, row h.symm⟩, fun x => ?_⟩
      rw [form_remainder hM]
      have v := value (-(M 0 0)⁻¹ * ∑ j, M 0 j.succ * x j) x
      rcases diagonal.lt_or_eq with h | h
      · have e : M 0 0 * (-(M 0 0)⁻¹ * ∑ j, M 0 j.succ * x j) ^ 2 +
            2 * (-(M 0 0)⁻¹ * ∑ j, M 0 j.succ * x j) * ∑ j, M 0 j.succ * x j =
              -((M 0 0)⁻¹ * (∑ j, M 0 j.succ * x j) ^ 2) := by
          field_simp
          ring
        linarith
      · simpa [← h] using v

end Elimination

section Groupoid

variable {G X : Type*} [Group G] [MulAction G X] [Fintype G] [Fintype X] [DecidableEq X]

/-- The sum of the weights of all arrows x -> y, at row y and column x. -/
def transfer {R : Type*} [CommSemiring R] (w : G → R) : Matrix X X R :=
  fun y x => ∑ g, if g • x = y then w g else 0

/-- Entries of a power sum the weights of all walks of m arrows. A walk is the list of its group
elements, with the last one applied first. -/
theorem transfer_pow {R : Type*} [CommSemiring R] (w : G → R) (m : ℕ) (x y : X) :
    (transfer w ^ m) y x =
      ∑ g : Fin m → G, if (List.ofFn g).prod • x = y then ∏ i, w (g i) else 0 := by
  induction m generalizing y with
  | zero => simp [Matrix.one_apply, eq_comm]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply, ← (Fin.consEquiv fun _ => G).sum_comp,
      Fintype.sum_prod_type]
    simp only [ih, transfer, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    simp [Fin.consEquiv, List.ofFn_succ, Fin.prod_univ_succ, mul_smul, ite_mul, mul_ite]

/-- The trace of a power is the weighted number of closed walks. -/
theorem trace_transfer_pow {R : Type*} [CommSemiring R] (w : G → R) (m : ℕ) :
    (transfer (X := X) w ^ m).trace =
      ∑ x : X, ∑ g : Fin m → G, if (List.ofFn g).prod • x = x then ∏ i, w (g i) else 0 := by
  simp [Matrix.trace, transfer_pow]

omit [DecidableEq X] in
open Classical in
/-- The sum of 1 / |Stab(x)| over one point of each orbit is |X| / |G|. -/
theorem cardinality_eq :
    ∑ ω : Quotient (MulAction.orbitRel G X), (1 : ℚ) / Nat.card (MulAction.stabilizer G ω.out) =
      Nat.card X / Nat.card G := by
  have h := MulAction.card_eq_sum_card_group_div_card_stabilizer G X
  have pos : (Nat.card G : ℚ) ≠ 0 := by simp
  rw [eq_div_iff pos, Nat.card_eq_fintype_card (α := X), h, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun ω _ => ?_
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.cast_div (Subgroup.card_subgroup_dvd_card _) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  ring

end Groupoid

section Threshold

/-- An error e is at most 2^(-n/m) exactly if its k-th power w satisfies w^m <= 2^(-n k). -/
theorem threshold_iff {e : ℝ} (he : 0 ≤ e) {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) (n : ℤ) :
    e ≤ (2 : ℝ) ^ (-((n : ℝ) / m)) ↔ (e ^ k) ^ m ≤ (2 : ℝ) ^ (-(n * k)) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have power : ((2 : ℝ) ^ (-((n : ℝ) / m))) ^ (k * m) = (2 : ℝ) ^ (-(n * k)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_intCast]
    congr 1
    push_cast
    field_simp
  rw [← pow_mul, ← power]
  exact (pow_le_pow_iff_left₀ he (by positivity) (mul_ne_zero hk hm)).symm

/-- The comparison in integers if n k is not negative. -/
theorem threshold_numerator {a b : ℤ} (hb : 0 < b) (s : ℕ) :
    (a : ℝ) / b ≤ (2 : ℝ) ^ (-(s : ℤ)) ↔ 2 ^ s * a ≤ b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [zpow_neg, zpow_natCast, div_le_iff₀ hb', inv_mul_eq_div, le_div_iff₀' (by positivity)]
  exact_mod_cast Iff.rfl

/-- The comparison in integers if n k is negative. -/
theorem threshold_denominator {a b : ℤ} (hb : 0 < b) (s : ℕ) :
    (a : ℝ) / b ≤ (2 : ℝ) ^ (-(-(s : ℤ))) ↔ a ≤ 2 ^ s * b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [neg_neg, zpow_natCast, div_le_iff₀ hb']
  exact_mod_cast Iff.rfl

end Threshold

end GeoZX.ArithmeticCurve
