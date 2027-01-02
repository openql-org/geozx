/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-/
import GeoZX.PauliFlow
import Mathlib.Algebra.BigOperators.Field

/-!
Gate constructions from docs/specifications/diagrams.md, phase blocks from
docs/specifications/phase-gadgets.md and frontier steps from docs/specifications/extraction.md.
-/

open Finset Matrix

namespace GeoZX.ZX

/-! ### Rotations -/

/-- `exp(iπα)`. -/
noncomputable def unitPhase (α : ℝ) : ℂ := phaseFactor α 1

theorem unitPhase_eq (α : ℝ) : unitPhase α = Complex.exp (Real.pi * α * Complex.I) := by
  simp [unitPhase, phaseFactor]

theorem unitPhase_add (α β : ℝ) : unitPhase (α + β) = unitPhase α * unitPhase β :=
  (phaseFactor_mul α β 1).symm

theorem unitPhase_zero : unitPhase 0 = 1 := phaseFactor_zero 1

theorem phaseFactor_one (α : ℝ) : phaseFactor α 1 = unitPhase α := rfl

theorem phaseFactor_at_zero (α : ℝ) : phaseFactor α 0 = 1 := by simp [phaseFactor]

/-- `RZ(a) = exp(-iπa/2) ZPhase(a)`. -/
noncomputable def rz (a : ℝ) : Matrix Bit Bit ℂ := unitPhase (-a / 2) • zMatrix a

/-- `RX(a) = exp(-iπa/2) XPhase(a)`. -/
noncomputable def rx (a : ℝ) : Matrix Bit Bit ℂ := unitPhase (-a / 2) • xMatrix a

/-- `RY(a) = ZPhase(1/2) RX(a) ZPhase(-1/2)`. -/
noncomputable def ry (a : ℝ) : Matrix Bit Bit ℂ := zMatrix (1 / 2) * rx a * zMatrix (-1 / 2)

/-- `U3(t,p,l) = ZPhase(p) RY(t) ZPhase(l)`. -/
noncomputable def u3 (t p l : ℝ) : Matrix Bit Bit ℂ := zMatrix p * ry t * zMatrix l

theorem unitPhase_half : unitPhase (1 / 2) = Complex.I := by
  rw [unitPhase_eq]
  refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
  congr 1
  push_cast
  ring

theorem unitPhase_neg_half : unitPhase (-1 / 2) = -Complex.I := by
  have h : unitPhase (1 / 2) * unitPhase (-1 / 2) = 1 := by
    rw [← unitPhase_add]
    norm_num [unitPhase_zero]
  rw [unitPhase_half] at h
  linear_combination (-Complex.I) * h + unitPhase (-1 / 2) * Complex.I_mul_I

/-- Entries of RZ: opposite half phases. -/
theorem rz_entries (a : ℝ) :
    rz a 0 0 = unitPhase (-a / 2) ∧ rz a 1 1 = unitPhase (a / 2) ∧ rz a 0 1 = 0 ∧
      rz a 1 0 = 0 := by
  have h : unitPhase (-a / 2) * unitPhase a = unitPhase (a / 2) := by
    rw [← unitPhase_add]
    congr 1
    ring
  simp [rz, zMatrix, phaseFactor_one, phaseFactor_at_zero, h]

theorem half_phases (a : ℝ) :
    unitPhase (-a / 2) = Complex.cos (Real.pi * a / 2) - Complex.sin (Real.pi * a / 2) * Complex.I ∧
      unitPhase (-a / 2) * unitPhase a =
        Complex.cos (Real.pi * a / 2) + Complex.sin (Real.pi * a / 2) * Complex.I := by
  rw [← unitPhase_add, unitPhase_eq, unitPhase_eq]
  constructor
  · rw [Complex.cos_sub_sin_I]
    congr 1
    push_cast
    ring
  · rw [← Complex.exp_mul_I]
    congr 1
    push_cast
    ring

/-- Entries of RX, that is `cos(πa/2) - i sin(πa/2) X`. -/
theorem rx_entries (a : ℝ) :
    rx a 0 0 = Complex.cos (Real.pi * a / 2) ∧ rx a 1 1 = Complex.cos (Real.pi * a / 2) ∧
      rx a 0 1 = -Complex.I * Complex.sin (Real.pi * a / 2) ∧
      rx a 1 0 = -Complex.I * Complex.sin (Real.pi * a / 2) := by
  have h2 := sqrt_two_mul_self
  obtain ⟨h, k⟩ := half_phases a
  have e (r c : Bit) : xMatrix a r c =
      (1 + sign (r + c) * unitPhase a) / 2 := by
    rw [← xSpider_two, xSpider, ← unitPhase_eq]
    simp [sign, pow_two, h2]
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  simp only [rx, Matrix.smul_apply, smul_eq_mul, e, h11, add_zero, zero_add, sign_zero, sign_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h / 2 + k / 2
  · linear_combination h / 2 + k / 2
  · linear_combination h / 2 - k / 2
  · linear_combination h / 2 - k / 2

/-- Entries of U3, as in the contract; `U3(t,0,0)` is RY. -/
theorem u3_entries (t p l : ℝ) :
    u3 t p l 0 0 = Complex.cos (Real.pi * t / 2) ∧
      u3 t p l 0 1 = -unitPhase l * Complex.sin (Real.pi * t / 2) ∧
      u3 t p l 1 0 = unitPhase p * Complex.sin (Real.pi * t / 2) ∧
      u3 t p l 1 1 = unitPhase (p + l) * Complex.cos (Real.pi * t / 2) := by
  obtain ⟨h00, h11, h01, h10⟩ := rx_entries t
  have hI := Complex.I_mul_I
  simp only [u3, ry, zMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, h00, h11, h01, h10,
    phaseFactor_one, phaseFactor_at_zero, unitPhase_half, unitPhase_neg_half, unitPhase_add]
  refine ⟨by ring, ?_, ?_, ?_⟩
  · linear_combination (Complex.sin (Real.pi * t / 2) * unitPhase l) * hI
  · linear_combination (-(Complex.sin (Real.pi * t / 2) * unitPhase p)) * hI
  · linear_combination
      (-(Complex.cos (Real.pi * t / 2) * unitPhase p * unitPhase l)) * hI

/-! ### Controlled constructions -/

/-- Half phases on both wires and their parity give a phase on the product. -/
theorem controlled_phase (α : ℝ) (c t : Bit) :
    phaseFactor (α / 2) c * phaseFactor (α / 2) t * phaseFactor (-α / 2) (t + c) =
      phaseFactor α (c * t) := by
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  have e : unitPhase (α / 2) * unitPhase (-α / 2) = 1 := by
    rw [← unitPhase_add, neg_div, add_neg_cancel, unitPhase_zero]
  have k : unitPhase (α / 2) * unitPhase (α / 2) = unitPhase α := by
    rw [← unitPhase_add, add_halves]
  rcases bit_cases c with rfl | rfl <;> rcases bit_cases t with rfl | rfl <;>
    simp [phaseFactor_one, phaseFactor_at_zero, h11, e, k]

/-- H on the target around CNOT is CZ: a sign exactly on `11`. -/
theorem cz_from_cnot (c r t : Bit) :
    ∑ s : Bit, hadamard r (s + c) * hadamard s t = if r = t then sign (c * t) else 0 := by
  have h2 := sqrt_two_mul_self
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  have q : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, h2, one_div]
  simp only [sum_bit, hadamard_eq_sign]
  rcases bit_cases c with rfl | rfl <;> rcases bit_cases r with rfl | rfl <;>
    rcases bit_cases t with rfl | rfl <;> simp [sign, h11, q] <;> norm_num

/-- CNOT, RZ on the target, CNOT is RZZ: the phase depends on the parity only. -/
theorem rzz_phase (a : ℝ) (x y : Bit) :
    unitPhase (-a / 2) * phaseFactor a (y + x) =
      if x = y then unitPhase (-a / 2) else unitPhase (a / 2) := by
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  have h : unitPhase (-a / 2) * unitPhase a = unitPhase (a / 2) := by
    rw [← unitPhase_add]
    congr 1
    ring
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
    simp [phaseFactor_one, phaseFactor_at_zero, h11, h]

/-- The bit flip, which CNOT applies to its target for control one. -/
def bitFlip : Matrix Bit Bit ℂ := Matrix.of fun r c => if r = c + 1 then 1 else 0

theorem mul_bit (A B : Matrix Bit Bit ℂ) (r c : Bit) :
    (A * B) r c = A r 0 * B 0 c + A r 1 * B 1 c := by
  rw [Matrix.mul_apply, sum_bit]

/-- The ABC construction: for control zero the factors cancel; for control one, with the
stated control phase, they give `exp(iπγ) U3(θ,φ,λ)`. -/
theorem controlled_u (θ φ l γ : ℝ) :
    (rz φ * ry (θ / 2)) * (ry (-θ / 2) * rz (-(φ + l) / 2)) * rz ((l - φ) / 2) = 1 ∧
      unitPhase ((φ + l) / 2 + γ) •
        ((rz φ * ry (θ / 2)) * bitFlip * (ry (-θ / 2) * rz (-(φ + l) / 2)) * bitFlip *
          rz ((l - φ) / 2)) = unitPhase γ • u3 θ φ l := by
  have ryE (t : ℝ) := u3_entries t 0 0
  have ry3 (t : ℝ) : u3 t 0 0 = ry t := by simp [u3, zMatrix_zero]
  simp only [ry3, add_zero, unitPhase_zero, neg_mul, one_mul] at ryE
  obtain ⟨a1, a2, a3, a4⟩ := ryE (θ / 2)
  obtain ⟨b1, b2, b3, b4⟩ := ryE (-θ / 2)
  obtain ⟨p1, p2, p3, p4⟩ := rz_entries φ
  obtain ⟨q1, q2, q3, q4⟩ := rz_entries (-(φ + l) / 2)
  obtain ⟨r1, r2, r3, r4⟩ := rz_entries ((l - φ) / 2)
  obtain ⟨v1, v2, v3, v4⟩ := u3_entries θ φ l
  have half : (Real.pi * (-θ / 2 : ℝ) / 2 : ℂ) = -(Real.pi * (θ / 2 : ℝ) / 2) := by
    push_cast
    ring
  have hs : Complex.sin (Real.pi * (-θ / 2 : ℝ) / 2) =
      -Complex.sin (Real.pi * (θ / 2 : ℝ) / 2) := by
    rw [half, Complex.sin_neg]
  have hc : Complex.cos (Real.pi * (-θ / 2 : ℝ) / 2) =
      Complex.cos (Real.pi * (θ / 2 : ℝ) / 2) := by
    rw [half, Complex.cos_neg]
  have dbl : (Real.pi * θ / 2 : ℂ) = 2 * (Real.pi * (θ / 2 : ℝ) / 2) := by
    push_cast
    ring
  have cs := Complex.sin_sq_add_cos_sq (Real.pi * (θ / 2 : ℝ) / 2)
  have c2 := Complex.cos_two_mul' (Real.pi * (θ / 2 : ℝ) / 2)
  have s2 := Complex.sin_two_mul (Real.pi * (θ / 2 : ℝ) / 2)
  rw [hs] at b2 b3
  rw [hc] at b1 b4
  rw [dbl, c2] at v1 v4
  rw [dbl, s2] at v2 v3
  set C := Complex.cos (Real.pi * (θ / 2 : ℝ) / 2)
  set S := Complex.sin (Real.pi * (θ / 2 : ℝ) / 2)
  have m0 : unitPhase (-φ / 2) * unitPhase (-(-(φ + l) / 2) / 2) *
      unitPhase (-((l - φ) / 2) / 2) = 1 := by
    rw [← unitPhase_add, ← unitPhase_add, ← unitPhase_zero]; congr 1; ring
  have m1 : unitPhase (φ / 2) * unitPhase (-(φ + l) / 2 / 2) *
      unitPhase ((l - φ) / 2 / 2) = 1 := by
    rw [← unitPhase_add, ← unitPhase_add, ← unitPhase_zero]; congr 1; ring
  have n00 : unitPhase ((φ + l) / 2 + γ) * (unitPhase (-φ / 2) * unitPhase (-(φ + l) / 2 / 2) *
      unitPhase (-((l - φ) / 2) / 2)) = unitPhase γ := by
    simp only [← unitPhase_add]; congr 1; ring
  have n01 : unitPhase ((φ + l) / 2 + γ) * (unitPhase (-φ / 2) * unitPhase (-(φ + l) / 2 / 2) *
      unitPhase ((l - φ) / 2 / 2)) * unitPhase 0 = unitPhase γ * unitPhase ((l - φ) / 2) := by
    simp only [← unitPhase_add]; congr 1; ring
  have f00 : bitFlip 0 0 = 0 := by simp [bitFlip]
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  have f01 : bitFlip 0 1 = 1 := by simp [bitFlip, h11]
  have f10 : bitFlip 1 0 = 1 := by simp [bitFlip]
  have f11 : bitFlip 1 1 = 0 := by simp [bitFlip, h11]
  clear n01
  constructor
  · ext r c
    rcases bit_cases r with rfl | rfl <;> rcases bit_cases c with rfl | rfl <;>
      simp only [mul_bit, a1, a2, a3, a4, b1, b2, b3, b4, p1, p2, p3, p4, q1, q2, q3, q4, r1, r2,
        r3, r4, Matrix.one_apply, ite_true, zero_ne_one, one_ne_zero, ite_false]
    · linear_combination (S ^ 2 + C ^ 2) * m0 + cs
    · ring
    · ring
    · linear_combination (S ^ 2 + C ^ 2) * m1 + cs
  · have w (x y z g : ℝ) (h : (φ + l) / 2 + γ + (x + y + z) = g) :
        unitPhase ((φ + l) / 2 + γ) * (unitPhase x * unitPhase y * unitPhase z) =
          unitPhase g := by
      simp only [← unitPhase_add, h]
    ext r c
    rcases bit_cases r with rfl | rfl <;> rcases bit_cases c with rfl | rfl <;>
      simp only [Matrix.smul_apply, smul_eq_mul, mul_bit, a1, a2, a3, a4, b1, b2, b3, b4, p1, p2,
        p3, p4, q1, q2, q3, q4, r1, r2, r3, r4, f00, f01, f10, f11, v1, v2, v3, v4]
    · linear_combination (C ^ 2 - S ^ 2) * n00
    · have k := w (-φ / 2) (-(-(φ + l) / 2) / 2) ((l - φ) / 2 / 2) (γ + l) (by ring)
      rw [unitPhase_add γ l] at k
      linear_combination (-(2 * S * C)) * k
    · have k := w (φ / 2) (-(φ + l) / 2 / 2) (-((l - φ) / 2) / 2) (γ + φ) (by ring)
      rw [unitPhase_add γ φ] at k
      linear_combination (2 * S * C) * k
    · have k := w (φ / 2) (-(-(φ + l) / 2) / 2) ((l - φ) / 2 / 2) (γ + (φ + l)) (by ring)
      rw [unitPhase_add γ (φ + l)] at k
      linear_combination (C ^ 2 - S ^ 2) * k

/-- Signed parities of a nonempty bit family add up to a multiple of the product. -/
theorem parity_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (b : ι → Bit) :
    ∑ S : Finset ι, (-1 : ℝ) ^ (S.card + 1) * ((parity S b).val : ℝ) =
      2 ^ (Fintype.card ι - 1) * ((∏ i, b i).val : ℝ) := by
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  have v1 : (1 : Bit).val = 1 := rfl
  have c1 : (ZMod.cast (1 : Bit) : ℝ) = 1 := by rw [← ZMod.natCast_val, v1, Nat.cast_one]
  let y : ι → ℝ := fun i => 1 - 2 * ((b i).val : ℝ)
  have par (S : Finset ι) : ((parity S b).val : ℝ) = (1 - ∏ i ∈ S, y i) / 2 := by
    induction S using Finset.induction_on with
    | empty => simp [parity]
    | insert a S ha ih =>
      have e : parity (insert a S) b = b a + parity S b := Finset.sum_insert ha
      rw [e, Finset.prod_insert ha]
      have h : ∏ i ∈ S, y i = 1 - 2 * ((parity S b).val : ℝ) := by linarith
      rw [h]
      rcases bit_cases (b a) with h | h <;> rcases bit_cases (parity S b) with k | k <;>
        norm_num [y, h, k, h11, c1]
  have expand (f : ι → ℝ) :
      ∑ S : Finset ι, (-1 : ℝ) ^ S.card * ∏ i ∈ S, f i = ∏ i, (1 - f i) := by
    have h := Finset.prod_one_add (f := fun i => -f i) (s := (Finset.univ : Finset ι))
    simp only [← sub_eq_add_neg, Finset.powerset_univ] at h
    rw [h]
    exact Finset.sum_congr rfl fun S _ => by rw [Finset.prod_neg]
  have ones := expand fun _ => 1
  have ys := expand y
  simp only [Finset.prod_const_one, mul_one, sub_self, Finset.prod_const,
    Finset.card_univ, zero_pow Fintype.card_ne_zero] at ones
  have prod : ∏ i, (1 - y i) = 2 ^ Fintype.card ι * ((∏ i, b i).val : ℝ) := by
    have e : ∏ i, (1 - y i) = 2 ^ Fintype.card ι * ∏ i, ((b i).val : ℝ) := by
      rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp [y]
    have mul : ∀ x z : Bit, (((x * z).val : ℕ) : ℝ) = x.val * z.val := fun x z => by
      rcases bit_cases x with rfl | rfl <;> simp [v1]
    have m (S : Finset ι) : ((∏ i ∈ S, b i).val : ℝ) = ∏ i ∈ S, ((b i).val : ℝ) := by
      induction S using Finset.induction_on with
      | empty => simp [v1]
      | insert a S ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul, ih]
    rw [e, m]
  have pow : (2 : ℝ) ^ Fintype.card ι = 2 * 2 ^ (Fintype.card ι - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel Fintype.card_pos]
  rw [prod, pow] at ys
  calc _ = ∑ S : Finset ι, ((-1 : ℝ) ^ S.card * ∏ i ∈ S, y i - (-1) ^ S.card) / 2 := by
        exact Finset.sum_congr rfl fun S _ => by rw [par, pow_succ]; ring
    _ = _ := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, ys, ones]
        ring

theorem phaseFactor_eq_exp (α : ℝ) (b : Bit) :
    phaseFactor α b = Complex.exp (Real.pi * (α * (b.val : ℝ) : ℝ) * Complex.I) := by
  have v1 : (1 : Bit).val = 1 := rfl
  rcases bit_cases b with rfl | rfl <;> simp [phaseFactor, v1]

/-- Ancilla-free many-control phase: parity phases `±α/2^(n-1)` give `α` on the product. -/
theorem many_controlled_phase {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (α : ℝ)
    (b : ι → Bit) :
    ∏ S : Finset ι, phaseFactor ((-1) ^ (S.card + 1) * α / 2 ^ (Fintype.card ι - 1))
      (parity S b) = phaseFactor α (∏ i, b i) := by
  simp only [phaseFactor_eq_exp]
  rw [← Complex.exp_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum]
  congr 4
  have h := parity_expansion b
  have p : (2 : ℝ) ^ (Fintype.card ι - 1) ≠ 0 := by positivity
  calc _ = α / 2 ^ (Fintype.card ι - 1) *
        ∑ S : Finset ι, (-1 : ℝ) ^ (S.card + 1) * ((parity S b).val : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ring
    _ = _ := by rw [h]; field_simp

/-- The retained closed component is exactly one global phase. -/
theorem closed_phase (φ : ℝ) :
    ∑ a : Bit, ∑ b : Bit, hadamard a a * hadamard a b * phaseFactor φ b = unitPhase φ := by
  have h2 := sqrt_two_mul_self
  have q : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, h2, one_div]
  simp only [sum_bit, hadamard_eq_sign, phaseFactor_one, phaseFactor_at_zero, mul_zero,
    mul_one, sign_zero, sign_one]
  linear_combination (2 * unitPhase φ) * q

/-- Zero preparation and projection: a degree-one X spider with factor `1/sqrt(2)`. -/
theorem zero_state (b : Bit) :
    (Real.sqrt 2 : ℂ)⁻¹ * xSpider 0 ![b] = if b = 0 then 1 else 0 := by
  have h2 := sqrt_two_mul_self
  have q : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, h2, one_div]
  rcases bit_cases b with rfl | rfl
  · simp only [xSpider, Fintype.card_fin, pow_one, div_eq_mul_inv]
    simp
    linear_combination 2 * q
  · simp [xSpider]

/-! ### Phase blocks -/

/-- A CNOT or ZPhase gate. -/
inductive BlockGate (n : ℕ) where
  | cnot (c t : Fin n) (distinct : c ≠ t)
  | z (q : Fin n) (α : ℝ)

/-- The corresponding program gate. -/
def BlockGate.gate {n : ℕ} : BlockGate n → Gate n
  | cnot c t d => .cnot c t d
  | z q α => .zPhase q α

/-- Input support of each current wire, and the accumulated parity phases. -/
structure PhaseBlock (n : ℕ) where
  support : Fin n → Finset (Fin n)
  phases : List (Finset (Fin n) × ℝ)

namespace PhaseBlock

variable {n : ℕ}

/-- CNOT adds the control parity to the target; ZPhase records its angle on a parity. -/
def step (B : PhaseBlock n) : BlockGate n → PhaseBlock n
  | .cnot c t _ => ⟨Function.update B.support t (symmDiff (B.support t) (B.support c)), B.phases⟩
  | .z q α => ⟨B.support, (B.support q, α) :: B.phases⟩

/-- Every wire starts as its own parity. -/
def start (n : ℕ) : PhaseBlock n := ⟨fun q => {q}, []⟩

/-- `|x> -> exp(iπ Σ α parity_S(x)) |A x>`. -/
noncomputable def matrix (B : PhaseBlock n) : Matrix (Fin n → Bit) (Fin n → Bit) ℂ :=
  Matrix.of fun r x => if r = (fun q => parity (B.support q) x) then
    (B.phases.map fun p => phaseFactor p.2 (parity p.1 x)).prod else 0

theorem parity_symmDiff (S T : Finset (Fin n)) (x : Fin n → Bit) :
    parity (symmDiff S T) x = parity S x + parity T x := by
  have two : ∀ r : Bit, r + r = 0 := by decide
  have e (U : Finset (Fin n)) : parity U x = ∑ i, if i ∈ U then x i else 0 := by
    simp [parity]
  rw [e, e, e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ S <;> by_cases k : i ∈ T <;> simp [Finset.mem_symmDiff, h, k, two]

theorem start_matrix : (start n).matrix = 1 := by
  ext r x
  simp [matrix, start, parity, Matrix.one_apply]

theorem step_matrix (B : PhaseBlock n) (g : BlockGate n) :
    (B.step g).matrix = g.gate.matrix * B.matrix := by
  ext r x
  rw [Matrix.mul_apply]
  simp only [matrix, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  cases g with
  | cnot c t d =>
    have e : (fun q => parity ((B.step (.cnot c t d)).support q) x) =
        cnotMap c t fun q => parity (B.support q) x := by
      funext q
      by_cases h : q = t
      · subst h
        simp [step, cnotMap, parity_symmDiff]
      · simp [step, cnotMap, h]
    rw [e]
    simp [BlockGate.gate, Gate.matrix, cnotMatrix, step]
  | z q α =>
    simp only [BlockGate.gate, Gate.matrix, onWire_apply, zMatrix, Matrix.diagonal_apply, step,
      List.map_cons, List.prod_cons]
    by_cases h : r = fun q => parity (B.support q) x
    · subst h
      simp
    · rw [ite_eq_right h]
      by_cases k : ∀ j, j ≠ q → r j = parity (B.support j) x
      · have : r q ≠ parity (B.support q) x := fun e =>
          h (funext fun j => if hj : j = q then hj ▸ e else k j hj)
        simp [this]
      · simp [k]

/-- A CNOT/ZPhase block is its linear map with its parity phases. -/
theorem block_matrix (l : List (BlockGate n)) :
    (l.foldl step (start n)).matrix = gatesMatrix (l.map BlockGate.gate) := by
  have h (l : List (BlockGate n)) (B : PhaseBlock n) :
      (l.foldl step B).matrix = gatesMatrix (l.map BlockGate.gate) * B.matrix := by
    induction l generalizing B with
    | nil => simp [gatesMatrix]
    | cons g l ih => simp [gatesMatrix, ih, step_matrix, mul_assoc]
  rw [h, start_matrix, mul_one]

/-- Total phase recorded on one support. -/
noncomputable def total (B : PhaseBlock n) (S : Finset (Fin n)) : ℝ :=
  (B.phases.map fun p => if p.1 = S then p.2 else 0).sum

theorem phases_merge (B : PhaseBlock n) (x : Fin n → Bit) :
    (B.phases.map fun p => phaseFactor p.2 (parity p.1 x)).prod =
      ∏ S, phaseFactor (B.total S) (parity S x) := by
  unfold total
  induction B.phases with
  | nil => simp [phaseFactor_zero]
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, ← phaseFactor_mul,
      Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single p.1]
    · simp
    · intro S _ h
      simp [Ne.symm h, phaseFactor_zero]
    · simp

/-- **Phase-block resynthesis.** Blocks with the same linear map and, on every support, the
same total phase modulo two have equal matrices. -/
theorem resynthesis (a b : List (BlockGate n))
    (linear : (a.foldl step (start n)).support = (b.foldl step (start n)).support)
    (phase : ∀ S, ∃ k : ℤ, (a.foldl step (start n)).total S =
      (b.foldl step (start n)).total S + 2 * k) :
    gatesMatrix (a.map BlockGate.gate) = gatesMatrix (b.map BlockGate.gate) := by
  rw [← block_matrix, ← block_matrix]
  ext r x
  have phases : ∏ S, phaseFactor ((a.foldl step (start n)).total S) (parity S x) =
      ∏ S, phaseFactor ((b.foldl step (start n)).total S) (parity S x) := by
    refine Finset.prod_congr rfl fun S _ => ?_
    obtain ⟨k, h⟩ := phase S
    rw [h, phaseFactor_add_two_mul]
  simp only [matrix, Matrix.of_apply, phases_merge, linear, phases]

end PhaseBlock

/-! ### Frontier extraction steps -/

section Frontier

variable {n : ℕ} {W : Type*} [Fintype W]

/-- Normalized H edges between frontier wires `y` and unprocessed vertices `w`. -/
noncomputable def frontier (M : Matrix (Fin n) W Bit) (y : Fin n → Bit) (w : W → Bit) : ℂ :=
  ∏ i, ∏ j, if M i j = 1 then hadamard (y i) (w j) else 1

/-- Number of frontier edges. -/
def frontierEdges (M : Matrix (Fin n) W Bit) : ℕ := ∑ i, ∑ j, (M i j).val

theorem frontier_eq (M : Matrix (Fin n) W Bit) (y : Fin n → Bit) (w : W → Bit) :
    frontier M y w = sign ((y ᵥ* M) ⬝ᵥ w) * (Real.sqrt 2 : ℂ)⁻¹ ^ frontierEdges M := by
  have v1 : (1 : Bit).val = 1 := rfl
  have e (i : Fin n) (j : W) : (if M i j = 1 then hadamard (y i) (w j) else 1) =
      sign (y i * M i j * w j) * (Real.sqrt 2 : ℂ)⁻¹ ^ (M i j).val := by
    rcases bit_cases (M i j) with h | h <;> simp [h, hadamard_eq_sign, sign_zero, v1]
  simp only [frontier, e, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← sign_sum]
  rw [frontierEdges]
  congr 2
  simp only [dotProduct, Matrix.vecMul, Finset.sum_mul]
  exact Finset.sum_comm

omit [Fintype W] in
/-- Add row `source` to row `target`. -/
def addRow (M : Matrix (Fin n) W Bit) (source target : Fin n) : Matrix (Fin n) W Bit :=
  Matrix.of fun i j => if i = target then M target j + M source j else M i j

/-- **Row addition.** The old frontier is the new one after an output CNOT controlled by the
target-row wire and targeting the source-row wire, times `sqrt(2)^(E_after - E_before)`. -/
theorem frontier_row_addition (M : Matrix (Fin n) W Bit) {source target : Fin n}
    (d : source ≠ target) (y : Fin n → Bit) (w : W → Bit) :
    frontier M y w = (Real.sqrt 2 : ℂ) ^
        ((frontierEdges (addRow M source target) : ℤ) - (frontierEdges M : ℤ)) *
      frontier (addRow M source target) (cnotMap target source y) w := by
  have h0 := sqrt_two_ne_zero
  have e : (cnotMap target source y) ᵥ* addRow M source target = y ᵥ* M := by
    have z : ∀ a b c d : Bit, a * (c + d) + (b + a) * d = a * c + b * d := by decide
    funext j
    simp only [Matrix.vecMul, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ target),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨d, Finset.mem_univ source⟩),
      ← Finset.add_sum_erase _ (fun i => y i * M i j) (Finset.mem_univ target),
      ← Finset.add_sum_erase _ (fun i => y i * M i j)
        (Finset.mem_erase.2 ⟨d, Finset.mem_univ source⟩), ← add_assoc, ← add_assoc]
    congr 1
    · simpa [cnotMap, addRow, d, d.symm] using z _ _ _ _
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_erase] at hi
      simp [cnotMap, addRow, hi.1, hi.2.1]
  rw [frontier_eq, frontier_eq, e, zpow_sub₀ h0, zpow_natCast, zpow_natCast, inv_pow, inv_pow]
  field_simp

/-- A frontier wire with a unique neighbor advances through one H gate. -/
theorem frontier_advance (ψ : Bit → ℂ) (y : Bit) :
    ∑ w : Bit, hadamard y w * ψ w = (hMatrix *ᵥ ψ) y := rfl

end Frontier

end GeoZX.ZX
