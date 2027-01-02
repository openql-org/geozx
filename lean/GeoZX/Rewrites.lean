/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-/
import GeoZX.PauliFlow

/-!
Local rewrite rules, from docs/specifications/rewrites.md and the normalization steps of
docs/specifications/graphlike.md. Leg families are arbitrary finite types, so external legs
may have any number, including zero.
-/

open Finset

namespace GeoZX.ZX

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem exp_phase_add (α β : ℝ) :
    Complex.exp (Real.pi * (α + β : ℝ) * Complex.I) =
      Complex.exp (Real.pi * α * Complex.I) * Complex.exp (Real.pi * β * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Z fusion along one Plain edge adds the phases, with no scalar. -/
theorem z_fusion (α β : ℝ) (l : ι → Bit) (r : κ → Bit) :
    ∑ s : Bit, zSpider α (Sum.elim l fun _ : Unit => s) *
      zSpider β (Sum.elim r fun _ : Unit => s) = zSpider (α + β) (Sum.elim l r) := by
  rw [sum_bit]
  simp only [zSpider, Sum.forall, Sum.elim_inl, Sum.elim_inr, exp_phase_add, forall_const,
    zero_ne_one, one_ne_zero, and_true, and_false, ite_false, add_zero, zero_add, ite_and]
  split_ifs <;> simp

/-- X fusion along one Plain edge adds the phases, with no scalar. -/
theorem x_fusion (α β : ℝ) (l : ι → Bit) (r : κ → Bit) :
    ∑ s : Bit, xSpider α (Sum.elim l fun _ : Unit => s) *
      xSpider β (Sum.elim r fun _ : Unit => s) = xSpider (α + β) (Sum.elim l r) := by
  have h2 := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  rw [sum_bit]
  simp only [xSpider, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, exp_phase_add,
    Fintype.card_sum, Fintype.card_unit, pow_add, pow_one, Finset.univ_unique,
    Finset.sum_singleton, add_zero]
  rcases bit_cases (∑ i, l i) with h | h <;> rcases bit_cases (∑ i, r i) with k | k <;>
    simp only [h, k, h11, zero_add, add_zero, ite_true, one_ne_zero, ite_false] <;>
    field_simp <;> rw [pow_two, h2] <;> ring

/-- A two-legged zero-phase spider of either color is an identity wire. -/
theorem spider_identity (a b : Bit) :
    zSpider 0 ![a, b] = (if a = b then 1 else 0) ∧
      xSpider 0 ![a, b] = (if a = b then 1 else 0) := by
  have h2 := sqrt_two_mul_self
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  constructor <;> rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [zSpider, xSpider, h11, pow_two, h2]

/-- Two H boxes joined by a Plain edge are an identity wire. -/
theorem hh_identity (a b : Bit) :
    ∑ s, hadamard a s * hadamard s b = if a = b then 1 else 0 := by
  have h := congrFun (congrFun hMatrix_mul_self a) b
  rwa [Matrix.mul_apply, Matrix.one_apply] at h

/-- Closing an identity over a Plain edge gives two; over an H edge it gives zero, so the
identity rule must not treat the H self-loop as a wire. -/
theorem closed_loops :
    (∑ s : Bit, zSpider 0 ![s, s]) = 2 ∧
      (∑ s : Bit, ∑ t : Bit, zSpider 0 ![s, t] * hadamard s t) = 0 := by
  constructor
  · simp only [sum_bit, (spider_identity _ _).1]
    norm_num
  · simp [sum_bit, (spider_identity _ _).1, hadamard_zero_left, hadamard_one_left]
    ring

/-- Hopf: two parallel Plain edges between opposite colors disconnect with factor `1/2`.
Any phases are allowed; the contract uses zero phases. -/
theorem hopf (α β : ℝ) (l : ι → Bit) (r : κ → Bit) :
    ∑ s : Bit, ∑ t : Bit, zSpider α (Sum.elim l ![s, t]) * xSpider β (Sum.elim r ![s, t]) =
      1 / 2 * (zSpider α l * xSpider β r) := by
  have h2 := sqrt_two_mul_self
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  simp only [sum_bit, zSpider, xSpider, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Fin.forall_fin_two, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.card_sum,
    Fintype.card_fin, pow_add, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [pow_two, h2]
  simp only [h11, zero_ne_one, one_ne_zero, and_true, and_false, and_self, ite_false, add_zero,
    zero_add, zero_mul]
  ring

/-- Bialgebra: the zero-phase square of two Z and two X spiders is one connected pair of
opposite colors with factor `1/sqrt(2)`. The Z legs move to X and the X legs to Z. -/
theorem bialgebra (a b c d : Bit) :
    ∑ p : Bit, ∑ q : Bit, ∑ r : Bit, ∑ s : Bit,
      zSpider 0 ![a, p, q] * zSpider 0 ![b, r, s] *
        (xSpider 0 ![c, p, r] * xSpider 0 ![d, q, s]) =
      (Real.sqrt 2 : ℂ)⁻¹ * ∑ t : Bit, xSpider 0 ![a, b, t] * zSpider 0 ![c, d, t] := by
  have h2 := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  have z (u v w : Bit) : zSpider 0 ![u, v, w] = if u = v ∧ u = w then 1 else 0 := by
    rcases bit_cases u with rfl | rfl <;> rcases bit_cases v with rfl | rfl <;>
      rcases bit_cases w with rfl | rfl <;> simp [zSpider, Fin.forall_fin_succ]
  have x (u v w : Bit) : xSpider 0 ![u, v, w] =
      if u + v + w = 0 then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
    have k : (1 + 1) / (Real.sqrt 2 : ℂ) ^ 3 = (Real.sqrt 2 : ℂ)⁻¹ := by
      field_simp
      linear_combination -h2
    rcases bit_cases (u + v + w) with h | h <;>
      simp [xSpider, Fin.sum_univ_three, h, k]
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  simp only [sum_bit, z, x]
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;> rcases bit_cases d with rfl | rfl <;>
    simp [h11]

/-- An X spider is a Z spider with a normalized H on every leg. -/
theorem color_change [DecidableEq ι] (α : ℝ) (legs : ι → Bit) :
    xSpider α legs = ∑ d : ι → Bit, zSpider α d * ∏ i, hadamard (d i) (legs i) := by
  have e : ∑ d : ι → Bit, zSpider α d * ∏ i, hadamard (d i) (legs i) =
      ∑ b, phaseFactor α b * ∏ i, hadamard b (legs i) := by
    simp_rw [zSpider_eq_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp_rw [mul_assoc, ← Finset.prod_mul_distrib]
    rw [← Finset.mul_sum, ← Fintype.prod_sum fun i t => (if t = b then (1 : ℂ) else 0) *
      hadamard t (legs i)]
    simp
  have x : xSpider α legs = (1 + (if parity univ legs = 0 then 1 else -1) *
      Complex.exp (Real.pi * α * Complex.I)) / (Real.sqrt 2 : ℂ) ^ Fintype.card ι := rfl
  rw [e, sum_bit, prod_hadamard, prod_hadamard, x]
  simp only [phaseFactor, ite_true, one_ne_zero, ite_false, Finset.card_univ]
  split_ifs <;> ring

/-- Two parallel H edges cancel with factor `1/2`. -/
theorem parallel_hadamard (a b : Bit) : hadamard a b * hadamard a b = 1 / 2 := by
  have h2 := sqrt_two_mul_self
  rw [hadamard_eq_sign, mul_mul_mul_comm, sign_mul_self, one_mul, ← mul_inv, h2, one_div]

/-- An H self-loop adds phase one with factor `1/sqrt(2)`. -/
theorem hadamard_loop (α : ℝ) (b : Bit) :
    phaseFactor α b * hadamard b b = (Real.sqrt 2 : ℂ)⁻¹ * phaseFactor (α + 1) b := by
  have h : phaseFactor 1 b = sign (b * b) := by
    have := phaseFactor_intCast 1 b
    rcases bit_cases b with rfl | rfl <;> simpa using this
  rw [hadamard_eq_sign, ← phaseFactor_mul, h]
  ring

/-- Replacing one local tensor by a multiple of another multiplies any contraction by that
number, whatever the surrounding diagram contributes. -/
theorem replace_in_context {L : Type*} [Fintype L] (context before after : L → ℂ) (c : ℂ)
    (h : ∀ l, before l = c * after l) :
    ∑ l, context l * before l = c * ∑ l, context l * after l := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [h]; ring

end GeoZX.ZX
