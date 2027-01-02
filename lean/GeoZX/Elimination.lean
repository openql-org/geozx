/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-/
import GeoZX.Routing
import Mathlib.SetTheory.Cardinal.Finite

/-!
Local complementation and pivoting, from docs/specifications/graphlike.md.

Both theorems equate complete tensors of whole diagrams, scalar included. Every normalized
Hadamard entry is split into a sign and one factor `1/sqrt(2)`, so the edge-count correction
`sqrt(2)^(E_after - E_before)` is derived rather than assumed.
-/

open Finset

namespace GeoZX.ZX

/-! ### Signs -/

/-- `(-1)^b`. -/
noncomputable def sign (b : Bit) : ℂ := if b = 0 then 1 else -1

theorem sign_zero : sign 0 = 1 := by simp [sign]

theorem sign_one : sign 1 = -1 := by simp [sign]

theorem sign_add_eq (a b : Bit) : sign (a + b) = sign a * sign b := sign_add a b

theorem sign_mul_self (b : Bit) : sign b * sign b = 1 := by
  rcases bit_cases b with rfl | rfl <;> simp [sign]

theorem sign_sum {ι : Type*} (S : Finset ι) (f : ι → Bit) :
    sign (∑ i ∈ S, f i) = ∏ i ∈ S, sign (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sign]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sign_add_eq, ih]

theorem hadamard_eq_sign (a b : Bit) :
    hadamard a b = sign (a * b) * (Real.sqrt 2 : ℂ)⁻¹ := by
  rcases bit_cases a with rfl | rfl
  · simp [hadamard_zero_left, sign]
  · simp [hadamard_one_left, sign, div_eq_mul_inv]

theorem sign_intCast (k : ℤ) : sign (k : Bit) = (-1 : ℂ) ^ k := by
  have two (r : Bit) : r + r = 0 := by revert r; decide
  rcases Int.even_or_odd k with h | h
  · rw [h.neg_one_zpow]
    obtain ⟨r, rfl⟩ := h
    simp [two, sign]
  · rw [h.neg_one_zpow]
    obtain ⟨r, rfl⟩ := h
    have : ((2 * r + 1 : ℤ) : Bit) = 1 := by
      push_cast
      rw [two_mul, two, zero_add]
    rw [this, sign_one]

/-- An integer phase is a Pauli phase: only a sign remains. -/
theorem phaseFactor_intCast (k : ℤ) (b : Bit) : phaseFactor k b = sign (k * b) := by
  rcases bit_cases b with rfl | rfl
  · simp [phaseFactor, sign]
  · have e : Complex.exp (Real.pi * ((k : ℝ) : ℂ) * Complex.I) = (-1 : ℂ) ^ k := by
      rw [← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul]
      congr 1
      push_cast
      ring
    rw [mul_one, sign_intCast, phaseFactor, ite_eq_right one_ne_zero, e]

/-! ### Sums over the removed bits -/

/-- The pivot sum of the contract, for all linear terms. -/
theorem pivot_bit_sum (p q : Bit) :
    ∑ s : Bit, ∑ t : Bit, sign (s * t + s * p + t * q) = 2 * sign (p * q) := by
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  simp only [sum_bit]
  rcases bit_cases p with rfl | rfl <;> rcases bit_cases q with rfl | rfl <;>
    simp [sign, h11] <;> norm_num

section Pairs

variable {W : Type*} [LinearOrder W]

/-- Insert one element into a product over unordered pairs. -/
theorem pairs_insert (f : W → W → ℂ) (hf : ∀ u v, f u v = f v u) {a : W} {N : Finset W}
    (ha : a ∉ N) :
    (∏ i ∈ insert a N, ∏ j ∈ insert a N, if i < j then f i j else 1) =
      (∏ j ∈ N, f a j) * ∏ i ∈ N, ∏ j ∈ N, if i < j then f i j else 1 := by
  have join (v : W) (hv : v ∈ N) :
      (if a < v then f a v else 1) * (if v < a then f v a else 1) = f a v := by
    have hne : v ≠ a := fun e => ha (e ▸ hv)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h, h.not_gt, hf v a]
    · simp [h, h.not_gt]
  have e : ∏ j ∈ N, f a j = (∏ j ∈ N, if a < j then f a j else 1) *
      ∏ j ∈ N, if j < a then f j a else 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v hv => (join v hv).symm
  simp only [Finset.prod_insert ha, Finset.prod_mul_distrib, lt_self_iff_false, ite_false, e]
  ring

/-- The local-complementation sum of the contract, for either square root `z` of `-1`:
a linear sign becomes phases `-z` and one sign for each pair of set bits. -/
theorem complement_bit_sum (N : Finset W) (c : W → Bit) (z : ℂ) (hz : z * z = -1) :
    1 + z * ∏ j ∈ N, sign (c j) =
      (1 + z) * (∏ j ∈ N, if c j = 0 then 1 else -z) *
        ∏ i ∈ N, ∏ j ∈ N, if i < j then sign (c i * c j) else 1 := by
  have sq : ∀ N : Finset W, (∏ j ∈ N, sign (c j)) * ∏ j ∈ N, sign (c j) = 1 := fun N => by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => sign_mul_self _
  induction N using Finset.induction_on with
  | empty => simp
  | insert a N ha ih =>
    rw [pairs_insert (fun i j => sign (c i * c j)) (fun _ _ => congrArg sign (mul_comm _ _)) ha,
      Finset.prod_insert ha, Finset.prod_insert ha]
    rcases bit_cases (c a) with h | h
    · simpa [h, sign_zero] using ih
    · simp only [h, sign_one, one_mul, one_ne_zero, ite_false]
      have s := sq N
      linear_combination (-z * ∏ j ∈ N, sign (c j)) * ih + z * z * s + hz

end Pairs

namespace Diagram

attribute [local instance 2000] LinearOrder.toDecidableEq
attribute [local instance] adjDecidable

local instance xorDecidable (p q : Prop) [Decidable p] [Decidable q] : Decidable (Xor p q) :=
  inferInstanceAs (Decidable ((p ∧ ¬q) ∨ (q ∧ ¬p)))

/-! ### Separating signs from normalization -/

/-- Number of undirected edges. -/
noncomputable def edgeCount {V : Type*} (G : SimpleGraph V) : ℕ := Nat.card G.edgeSet

/-- Hadamard signs of all edges, without normalization. -/
noncomputable def signs {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (b : V → Bit) : ℂ :=
  ∏ u, ∏ v, if u < v then (if G.Adj u v then sign (b u * b v) else 1) else 1

/-- The number of undirected edges is the number of adjacent pairs `u < v`. -/
theorem edgeCount_eq {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    edgeCount G = (univ.filter fun p : V × V => p.1 < p.2 ∧ G.Adj p.1 p.2).card := by
  let f : {p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2} → G.edgeSet :=
    fun p => ⟨s(p.1.1, p.1.2), p.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a, b⟩, h, _⟩ ⟨⟨c, d⟩, h', _⟩ e
      have e' : s(a, b) = s(c, d) := congrArg Subtype.val e
      rcases Sym2.eq_iff.1 e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd h (not_lt_of_gt h')
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := he
        rcases lt_or_gt_of_ne hab.ne with h | h
        · exact ⟨⟨(a, b), h, hab⟩, rfl⟩
        · exact ⟨⟨(b, a), h, hab.symm⟩, Subtype.ext Sym2.eq_swap⟩
  rw [edgeCount, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

section Sums

variable {V : Type*} [Fintype V] [LinearOrder V] {m n : ℕ}

/-- A summand with every factor `1/sqrt(2)` removed. -/
noncomputable def signTerm (D : Diagram V m n) (x : Fin m → Bit) (y : Fin n → Bit)
    (b : V → Bit) : ℂ :=
  (∏ v, phaseFactor (D.phase v) (b v)) * signs D.graph b *
    ((∏ i, if x i = b (D.output i) then (1 : ℂ) else 0) *
      ∏ i, if y i = b (D.input i) then (1 : ℂ) else 0)

/-- One summand is `sqrt(2)^(-E)` times a term whose H edges are signs. -/
theorem term_eq_signTerm (D : Diagram V m n) (x : Fin m → Bit) (y : Fin n → Bit)
    (b : V → Bit) :
    D.term x y b = (Real.sqrt 2 : ℂ) ^ (-(edgeCount D.graph : ℤ)) * D.signTerm x y b := by
  have h : (∏ u, ∏ v, if u < v then D.link b u v else 1) =
      signs D.graph b * (Real.sqrt 2 : ℂ) ^ (-(edgeCount D.graph : ℤ)) := by
    have hc : (Real.sqrt 2 : ℂ) ^ (-(edgeCount D.graph : ℤ)) =
        ∏ u, ∏ v, if u < v then (if D.graph.Adj u v then (Real.sqrt 2 : ℂ)⁻¹ else 1) else 1 := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, edgeCount_eq, ← Finset.prod_const,
        Finset.prod_filter, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
      by_cases h1 : u < v <;> by_cases h2 : D.graph.Adj u v <;> simp [h1, h2]
    rw [hc, signs, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases h1 : u < v <;> by_cases h2 : D.graph.Adj u v <;>
      simp [h1, h2, link, hadamard_eq_sign]
  rw [term, h, signTerm]
  ring

/-- Two diagrams agree when their sign sums differ by `μ` and the scalar carries `μ` and the
edge-count correction. -/
theorem tensor_eq_of_signSum {W : Type*} [Fintype W] [LinearOrder W] (D : Diagram V m n)
    (D' : Diagram W m n) (μ : ℂ)
    (hs : D'.scalar = D.scalar * μ *
      (Real.sqrt 2 : ℂ) ^ ((edgeCount D'.graph : ℤ) - edgeCount D.graph))
    (h : ∀ x y, ∑ b, D.signTerm x y b = μ * ∑ c, D'.signTerm x y c) :
    D'.tensor = D.tensor := by
  funext x y
  simp_rw [tensor_eq_sum_term, term_eq_signTerm, ← Finset.mul_sum]
  rw [h, hs, sub_eq_add_neg, zpow_add₀ sqrt_two_ne_zero]
  have e : (Real.sqrt 2 : ℂ) ^ (edgeCount D'.graph : ℤ) *
      (Real.sqrt 2 : ℂ) ^ (-(edgeCount D'.graph : ℤ)) = 1 := by
    rw [← zpow_add₀ sqrt_two_ne_zero]
    simp
  linear_combination (D.scalar * μ * (Real.sqrt 2 : ℂ) ^ (-(edgeCount D.graph : ℤ)) *
    ∑ c, D'.signTerm x y c) * e

/-- Changing stored phases by even integers does not change the tensor. -/
theorem tensor_phase_mod_two (D : Diagram V m n) (k : V → ℤ) :
    ({ D with phase := fun v => D.phase v + 2 * k v } : Diagram V m n).tensor = D.tensor := by
  funext x y
  rw [tensor_eq_sum_term, tensor_eq_sum_term]
  simp only [term, link, phaseFactor_add_two_mul]

/-- Symmetric difference of a simple graph with a relation multiplies the edge signs. -/
theorem signs_toggle (G G' : SimpleGraph V) (T : V → V → Prop) [DecidableRel T]
    (h : ∀ u v, G'.Adj u v ↔ u ≠ v ∧ Xor (G.Adj u v) (T u v)) (b : V → Bit) :
    signs G' b = signs G b *
      ∏ u, ∏ v, if u < v then (if T u v then sign (b u * b v) else 1) else 1 := by
  rw [signs, signs, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hl : u < v
  · by_cases h1 : G.Adj u v <;> by_cases h2 : T u v <;>
      simp [hl, hl.ne, h u v, h1, h2, Xor, sign_mul_self]
  · simp [hl]

end Sums

/-! ### Local complementation -/

section LocalComplement

variable {V : Type*} [Fintype V] [LinearOrder V] {m n : ℕ}

/-- Vertices other than `v`. -/
abbrev Others (v : V) := {w : V // w ≠ v}

theorem prod_split_one (v : V) (g : V → ℂ) : ∏ w, g w = g v * ∏ w : Others v, g w := by
  rw [← Finset.mul_prod_erase univ g (mem_univ v),
    Finset.prod_subtype (univ.erase v) (p := fun w => w ≠ v) (by simp) g]

/-- Split all pairs at one deleted vertex. -/
theorem pairs_split_one (v : V) (f : V → V → ℂ) (hf : ∀ u w, f u w = f w u) :
    (∏ u, ∏ w, if u < w then f u w else 1) =
      (∏ w : Others v, f v w) * ∏ u : Others v, ∏ w : Others v, if u < w then f u w else 1 := by
  have hu : (univ : Finset V) = insert v (univ.erase v) := by simp
  have hp (g : V → ℂ) : ∏ w ∈ univ.erase v, g w = ∏ w : Others v, g w :=
    Finset.prod_subtype (univ.erase v) (p := fun w => w ≠ v) (by simp) g
  conv_lhs => rw [hu]
  rw [pairs_insert f hf (by simp), hp, hp]
  congr 1
  exact Finset.prod_congr rfl fun u _ => hp _

theorem sum_split_one (v : V) (F : (Others v → Bit) → Bit → ℂ) :
    ∑ b : V → Bit, F (fun w => b w) (b v) = ∑ c, ∑ s, F c s := by
  let e : (V → Bit) ≃ (Others v → Bit) × Bit :=
    { toFun := fun b => (fun w => b w, b v)
      invFun := fun q w => if h : w = v then q.2 else q.1 ⟨w, h⟩
      left_inv := fun b => by
        funext w
        by_cases h : w = v <;> simp [h]
      right_inv := fun q => by
        refine Prod.ext (funext fun w => ?_) ?_
        · simp [w.2]
        · simp }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Delete `v` and complement the simple graph on its neighbors. -/
def complementGraph (G : SimpleGraph V) (v : V) : SimpleGraph (Others v) where
  Adj i j := i ≠ j ∧ Xor (G.Adj i j) (G.Adj v i ∧ G.Adj v j)
  symm := ⟨fun i j h => ⟨h.1.symm, by
    have := h.2
    rwa [G.adj_comm i j, and_comm (a := G.Adj v i)] at this⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Local complementation at an internal spider: subtract its phase from every neighbor and
multiply by `(1 + exp(iπ phase)) sqrt(2)^(E_after - E_before)`. -/
noncomputable def localComplement (D : Diagram V m n) (v : V) (hout : ∀ i, D.output i ≠ v)
    (hin : ∀ i, D.input i ≠ v) : Diagram (Others v) m n where
  graph := complementGraph D.graph v
  phase w := D.phase w - if D.graph.Adj v w then D.phase v else 0
  output i := ⟨D.output i, hout i⟩
  input i := ⟨D.input i, hin i⟩
  scalar := D.scalar * (1 + phaseFactor (D.phase v) 1) *
    (Real.sqrt 2 : ℂ) ^ ((edgeCount (complementGraph D.graph v) : ℤ) - edgeCount D.graph)

theorem half_phase_sq (α : ℝ) (k : ℤ) (h : α = 1 / 2 + k) :
    phaseFactor α 1 * phaseFactor α 1 = -1 := by
  rw [phaseFactor_mul, h, show (1 / 2 + (k : ℝ) + (1 / 2 + k)) = 1 + 2 * k by ring,
    phaseFactor_add_two_mul]
  simp [phaseFactor]

/-- **Local complementation.** Removing an internal spider of phase `±π/2`, modulo `2π`,
preserves the complete tensor exactly for an arbitrary surrounding diagram. -/
theorem local_complement_tensor (D : Diagram V m n) (v : V) (hout : ∀ i, D.output i ≠ v)
    (hin : ∀ i, D.input i ≠ v) (k : ℤ) (hv : D.phase v = 1 / 2 + k) :
    (D.localComplement v hout hin).tensor = D.tensor := by
  set z := phaseFactor (D.phase v) 1 with hz
  have hzz : z * z = -1 := half_phase_sq _ k hv
  refine tensor_eq_of_signSum D _ (1 + z) rfl fun x y => ?_
  let N : Finset (Others v) := univ.filter fun w => D.graph.Adj v w
  -- The source summand, factored at the deleted bit.
  have split (b : V → Bit) : D.signTerm x y b =
      ((∏ w : Others v, phaseFactor (D.phase w) (b w)) *
        signs (D.graph.comap Subtype.val) (fun w : Others v => b w) *
        ((∏ i, if x i = b (D.output i) then (1 : ℂ) else 0) *
          ∏ i, if y i = b (D.input i) then (1 : ℂ) else 0)) *
        (phaseFactor (D.phase v) (b v) * ∏ w ∈ N, sign (b v * b w)) := by
    have e : signs D.graph b = (∏ w ∈ N, sign (b v * b w)) *
        signs (D.graph.comap Subtype.val) (fun w : Others v => b w) := by
      rw [signs, pairs_split_one v (fun u w => if D.graph.Adj u w then sign (b u * b w) else 1)
        (fun u w => by simp only [D.graph.adj_comm u w, mul_comm (b u)])]
      congr 1
      rw [Finset.prod_filter]
    rw [signTerm, prod_split_one v, e]
    ring
  simp_rw [split]
  rw [sum_split_one v fun c s =>
    ((∏ w : Others v, phaseFactor (D.phase w) (c w)) *
      signs (D.graph.comap Subtype.val) c *
      ((∏ i, if x i = c ⟨D.output i, hout i⟩ then (1 : ℂ) else 0) *
        ∏ i, if y i = c ⟨D.input i, hin i⟩ then (1 : ℂ) else 0)) *
      (phaseFactor (D.phase v) s * ∏ w ∈ N, sign (s * c w)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, sum_bit]
  have h0 : phaseFactor (D.phase v) 0 = 1 := by simp [phaseFactor]
  simp only [zero_mul, one_mul, sign_zero, Finset.prod_const_one, h0, mul_one, ← hz]
  rw [complement_bit_sum N c z hzz]
  -- The result summand, with toggled signs and shifted phases.
  have hs : signs (D.localComplement v hout hin).graph c =
      signs (D.graph.comap Subtype.val) c *
        ∏ i ∈ N, ∏ j ∈ N, if i < j then sign (c i * c j) else 1 := by
    rw [signs_toggle (D.graph.comap Subtype.val) (D.localComplement v hout hin).graph
      (fun i j => D.graph.Adj v i ∧ D.graph.Adj v j) (fun _ _ => Iff.rfl) c]
    congr 1
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : D.graph.Adj v i
    · rw [ite_eq_left hi, Finset.prod_filter]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : D.graph.Adj v j <;> simp [hi, hj]
    · simp [hi]
  have hp : ∏ w, phaseFactor ((D.localComplement v hout hin).phase w) (c w) =
      (∏ w : Others v, phaseFactor (D.phase w) (c w)) *
        ∏ j ∈ N, if c j = 0 then 1 else -z := by
    rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hneg : phaseFactor (-D.phase v) 1 = -z := by
      have e : z * phaseFactor (-D.phase v) 1 = 1 := by
        rw [hz, phaseFactor_mul, add_neg_cancel, phaseFactor_zero]
      linear_combination (-z) * e + phaseFactor (-D.phase v) 1 * hzz
    by_cases hw : D.graph.Adj v w
    · simp only [localComplement, ite_eq_left hw, sub_eq_add_neg, ← phaseFactor_mul]
      rcases bit_cases (c w) with h | h
      · simp [h, phaseFactor]
      · simp [h, hneg]
    · simp [localComplement, hw]
  have ho : (∏ i, if x i = c ((D.localComplement v hout hin).output i) then (1 : ℂ) else 0) =
      ∏ i, if x i = c ⟨D.output i, hout i⟩ then (1 : ℂ) else 0 := rfl
  have hi : (∏ i, if y i = c ((D.localComplement v hout hin).input i) then (1 : ℂ) else 0) =
      ∏ i, if y i = c ⟨D.input i, hin i⟩ then (1 : ℂ) else 0 := rfl
  rw [signTerm, hs, hp, ho, hi]
  ring

/-- The multiplier for phase `1/2` as a factored power of `sqrt(2)` and a phase. -/
theorem complement_factor_half : 1 + phaseFactor (1 / 2) 1 = factorValue 1 (1 / 4) := by
  have h2 := sqrt_two_mul_self
  have e : phaseFactor (1 / 4) 1 = omega := by
    have := phaseFactor_quarter 1
    simpa using this
  have i : phaseFactor (1 / 2) 1 = Complex.I := by
    rw [phaseFactor, ite_eq_right one_ne_zero]
    refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
    congr 1
    push_cast
    ring
  rw [factorValue, e, i, omega_eq, zpow_one]
  linear_combination (-(1 + Complex.I) / 2) * h2

/-- The multiplier for phase `3/2`, the canonical representative of `-1/2`. -/
theorem complement_factor_three_half :
    1 + phaseFactor (3 / 2) 1 = factorValue 1 (7 / 4) := by
  have h := congrArg star complement_factor_half
  rw [star_factorValue, star_add, star_one, star_phaseFactor] at h
  have e1 : (3 / 2 : ℝ) = -(1 / 2) + 2 * ((1 : ℤ) : ℝ) := by norm_num
  have e2 : (7 / 4 : ℝ) = -(1 / 4) + 2 * ((1 : ℤ) : ℝ) := by norm_num
  rw [e1, phaseFactor_add_two_mul, h, factorValue, factorValue, e2, phaseFactor_add_two_mul]

end LocalComplement

/-! ### Pivot -/

section Pivot

variable {V : Type*} [Fintype V] [LinearOrder V] {m n : ℕ}

/-- Delete `u` and `v` and toggle `i-j` once for each of the ordered memberships
`(i,j) ∈ A × B` and `(j,i) ∈ A × B`; two shared neighbors are therefore unchanged. -/
def pivotGraph (G : SimpleGraph V) (u v : V) : SimpleGraph (Rest u v) where
  Adj i j := i ≠ j ∧ Xor (G.Adj i j)
    (Xor (G.Adj u i ∧ G.Adj v j) (G.Adj u j ∧ G.Adj v i))
  symm := ⟨fun i j h => ⟨h.1.symm, by
    have := h.2
    rwa [G.adj_comm i j, xor_comm (G.Adj u i ∧ G.Adj v j)] at this⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] [LinearOrder V] in
/-- Two toggles cancel: an edge between shared neighbors is kept as it was. -/
theorem pivotGraph_shared (G : SimpleGraph V) {u v : V} {i j : Rest u v} (hij : i ≠ j)
    (hi : G.Adj u i ∧ G.Adj v i) (hj : G.Adj u j ∧ G.Adj v j) :
    (pivotGraph G u v).Adj i j ↔ G.Adj i j := by
  simp [pivotGraph, Xor, hij, hi, hj]

/-- Pivot at an adjacent pair: add the phase of `v` to neighbors of `u`, the phase of `u` to
neighbors of `v` and one to shared neighbors, with multiplier
`2 (-1)^(ab) sqrt(2)^(E_after - E_before)`. -/
noncomputable def pivot (D : Diagram V m n) (u v : V) (a b : ℤ)
    (hout : ∀ i, D.output i ≠ u ∧ D.output i ≠ v) (hin : ∀ i, D.input i ≠ u ∧ D.input i ≠ v) :
    Diagram (Rest u v) m n where
  graph := pivotGraph D.graph u v
  phase w := D.phase w + (if D.graph.Adj u w then (b : ℝ) else 0) +
    (if D.graph.Adj v w then (a : ℝ) else 0) +
    if D.graph.Adj u w ∧ D.graph.Adj v w then 1 else 0
  output i := ⟨D.output i, hout i⟩
  input i := ⟨D.input i, hin i⟩
  scalar := D.scalar * (2 * (-1) ^ (a * b)) *
    (Real.sqrt 2 : ℂ) ^ ((edgeCount (pivotGraph D.graph u v) : ℤ) - edgeCount D.graph)

/-- The product of all ordered `A × B` signs is a diagonal part and the toggled edges. -/
theorem prod_cross {W : Type*} [Fintype W] [LinearOrder W] (A B : W → Prop) [DecidablePred A]
    [DecidablePred B] (c : W → Bit) :
    (∏ i, ∏ j, if A i ∧ B j then sign (c i * c j) else 1) =
      (∏ i, if A i ∧ B i then sign (c i) else 1) *
        ∏ i, ∏ j, if i < j then
          (if Xor (A i ∧ B j) (A j ∧ B i) then sign (c i * c j) else 1) else 1 := by
  let g : W → W → ℂ := fun i j => if A i ∧ B j then sign (c i * c j) else 1
  have sq (x : Bit) : x * x = x := by revert x; decide
  have parts (i j : W) : g i j = (if i = j then g i j else 1) *
      ((if i < j then g i j else 1) * if j < i then g i j else 1) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have flip : (∏ i, ∏ j, if j < i then g i j else 1) = ∏ i, ∏ j, if i < j then g j i else 1 :=
    Finset.prod_comm
  calc (∏ i, ∏ j, g i j)
      = (∏ i, g i i) * ((∏ i, ∏ j, if i < j then g i j else 1) *
          ∏ i, ∏ j, if j < i then g i j else 1) := by
        simp_rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have d : g i i = ∏ j, if i = j then g i j else 1 := by simp
        rw [d, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => parts i j
    _ = _ := by
        rw [flip]
        congr 1
        · simp [g, sq]
        · rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hl : i < j
          · by_cases h1 : A i ∧ B j <;> by_cases h2 : A j ∧ B i <;>
              simp [g, hl, h1, h2, Xor, sign_mul_self, mul_comm (c j)]
          · simp [hl]

/-- **Pivot.** Removing an adjacent internal pair with phases `aπ` and `bπ` preserves the
complete tensor exactly, for arbitrary shared neighbors, existing edges and surroundings. -/
theorem pivot_tensor (D : Diagram V m n) (u v : V) (a b : ℤ) (huv : D.graph.Adj u v)
    (hout : ∀ i, D.output i ≠ u ∧ D.output i ≠ v) (hin : ∀ i, D.input i ≠ u ∧ D.input i ≠ v)
    (hu : D.phase u = a) (hv : D.phase v = b) :
    (D.pivot u v a b hout hin).tensor = D.tensor := by
  refine tensor_eq_of_signSum D _ (2 * (-1) ^ (a * b)) rfl fun x y => ?_
  let A : Finset (Rest u v) := univ.filter fun w => D.graph.Adj u w
  let B : Finset (Rest u v) := univ.filter fun w => D.graph.Adj v w
  have split (f : V → Bit) : D.signTerm x y f =
      ((∏ w : Rest u v, phaseFactor (D.phase w) (f w)) *
        signs (D.graph.comap Subtype.val) (fun w : Rest u v => f w) *
        ((∏ i, if x i = f (D.output i) then (1 : ℂ) else 0) *
          ∏ i, if y i = f (D.input i) then (1 : ℂ) else 0)) *
        sign (f u * f v + f u * (∑ w ∈ A, f w + a) + f v * (∑ w ∈ B, f w + b)) := by
    have e : signs D.graph f = sign (f u * f v) * (∏ w ∈ A, sign (f u * f w)) *
        (∏ w ∈ B, sign (f v * f w)) *
        signs (D.graph.comap Subtype.val) (fun w : Rest u v => f w) := by
      rw [signs, pairs_split huv.ne
        (fun i j => if D.graph.Adj i j then sign (f i * f j) else 1)
        (fun i j => by simp only [D.graph.adj_comm i j, mul_comm (f i)]), ite_eq_left huv]
      congr 1
      rw [Finset.prod_filter, Finset.prod_filter]
    have q : sign (f u * f v + f u * (∑ w ∈ A, f w + a) + f v * (∑ w ∈ B, f w + b)) =
        sign (f u * f v) * (∏ w ∈ A, sign (f u * f w)) * (∏ w ∈ B, sign (f v * f w)) *
          (sign (a * f u) * sign (b * f v)) := by
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      simp only [sign_add_eq, sign_sum]
      rw [mul_comm (f u) (a : Bit), mul_comm (f v) (b : Bit)]
      ring
    rw [signTerm, prod_split_pair huv.ne, e, q, hu, hv, phaseFactor_intCast,
      phaseFactor_intCast]
    ring
  simp_rw [split]
  rw [sum_split_pair huv.ne fun c s t =>
    ((∏ w : Rest u v, phaseFactor (D.phase w) (c w)) *
      signs (D.graph.comap Subtype.val) c *
      ((∏ i, if x i = c ⟨D.output i, hout i⟩ then (1 : ℂ) else 0) *
        ∏ i, if y i = c ⟨D.input i, hin i⟩ then (1 : ℂ) else 0)) *
      sign (s * t + s * (∑ w ∈ A, c w + a) + t * (∑ w ∈ B, c w + b)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [← Finset.mul_sum]
  rw [pivot_bit_sum]
  -- Expand the product of the two linear forms.
  have hq : sign ((∑ w ∈ A, c w + a) * (∑ w ∈ B, c w + b)) =
      (∏ i : Rest u v, ∏ j : Rest u v,
        if D.graph.Adj u i ∧ D.graph.Adj v j then sign (c i * c j) else 1) *
        (∏ w ∈ A, sign (b * c w)) * (∏ w ∈ B, sign (a * c w)) * (-1) ^ (a * b) := by
    have e1 : (∑ w ∈ A, c w + a) * (∑ w ∈ B, c w + b) =
        (∑ i ∈ A, ∑ j ∈ B, c i * c j) + (∑ w ∈ A, b * c w) + (∑ w ∈ B, a * c w) +
          ((a * b : ℤ) : Bit) := by
      rw [← Finset.sum_mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      push_cast
      ring
    rw [e1]
    simp only [sign_add_eq, sign_sum, sign_intCast]
    congr 3
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : D.graph.Adj u i
    · rw [ite_eq_left hi, Finset.prod_filter]
      simp [hi]
    · simp [hi]
  have hs : signs (D.pivot u v a b hout hin).graph c =
      signs (D.graph.comap Subtype.val) c *
        ∏ i : Rest u v, ∏ j : Rest u v, if i < j then
          (if Xor (D.graph.Adj u i ∧ D.graph.Adj v j) (D.graph.Adj u j ∧ D.graph.Adj v i)
            then sign (c i * c j) else 1) else 1 :=
    signs_toggle (D.graph.comap Subtype.val) (D.pivot u v a b hout hin).graph
      (fun i j => Xor (D.graph.Adj u i ∧ D.graph.Adj v j) (D.graph.Adj u j ∧ D.graph.Adj v i))
      (fun _ _ => Iff.rfl) c
  have hp : ∏ w, phaseFactor ((D.pivot u v a b hout hin).phase w) (c w) =
      (∏ w : Rest u v, phaseFactor (D.phase w) (c w)) * (∏ w ∈ A, sign (b * c w)) *
        (∏ w ∈ B, sign (a * c w)) *
        ∏ w : Rest u v, if D.graph.Adj u w ∧ D.graph.Adj v w then sign (c w) else 1 := by
    rw [Finset.prod_filter, Finset.prod_filter]
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    have one : phaseFactor 1 (c w) = sign (c w) := by
      have := phaseFactor_intCast 1 (c w)
      simpa using this
    simp only [pivot, ← phaseFactor_mul]
    by_cases h : D.graph.Adj u w <;> by_cases k : D.graph.Adj v w <;>
      simp only [h, k, and_true, and_false, ite_true, ite_false, phaseFactor_intCast,
        phaseFactor_zero, one]
  have ho : (∏ i, if x i = c ((D.pivot u v a b hout hin).output i) then (1 : ℂ) else 0) =
      ∏ i, if x i = c ⟨D.output i, hout i⟩ then (1 : ℂ) else 0 := rfl
  have hi : (∏ i, if y i = c ((D.pivot u v a b hout hin).input i) then (1 : ℂ) else 0) =
      ∏ i, if y i = c ⟨D.input i, hin i⟩ then (1 : ℂ) else 0 := rfl
  rw [hq, prod_cross (fun i : Rest u v => D.graph.Adj u i) (fun i => D.graph.Adj v i) c,
    signTerm, hs, hp, ho, hi]
  ring

/-- The pivot multiplier `±2` as a factored power of `sqrt(2)` and a Pauli phase. -/
theorem pivot_factor (a b : ℤ) :
    2 * (-1 : ℂ) ^ (a * b) = factorValue 2 ((a * b : ℤ) : ℝ) := by
  rw [factorValue, phaseFactor_intCast, mul_one, sign_intCast]
  congr 1
  have := sqrt_two_mul_self
  rw [zpow_ofNat, sq, this]

end Pivot

end Diagram
end GeoZX.ZX
