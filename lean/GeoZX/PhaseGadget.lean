/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-/
import GeoZX.Tensor

/-!
Equal-support phase-gadget fusion, from docs/specifications/graph-gadgets.md.

The final theorems equate complete tensors of whole diagrams, including the scalar, for
every ordered output/input assignment. The surrounding diagram is arbitrary.
-/

open Finset

namespace GeoZX.ZX

/-- Exclusive or of the bits on a finite support. -/
def parity {V : Type*} (S : Finset V) (b : V → Bit) : Bit := ∑ j ∈ S, b j

/-- The normalization `sqrt(2)^(1-k)` of one gadget with support size `k`. -/
noncomputable def gadgetFactor (k : ℕ) : ℂ := (Real.sqrt 2 : ℂ) ^ (1 - (k : ℤ))

theorem sqrt_two_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  simp

theorem sqrt_two_mul_self : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  simp

theorem hadamard_zero_left (b : Bit) : hadamard 0 b = 1 / (Real.sqrt 2 : ℂ) := by
  simp [hadamard]

theorem bit_cases (b : Bit) : b = 0 ∨ b = 1 := by
  revert b
  decide

theorem hadamard_one_left (b : Bit) :
    hadamard 1 b = (if b = 0 then 1 else -1) / (Real.sqrt 2 : ℂ) := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rcases bit_cases b with rfl | rfl <;> simp [hadamard, h1]

theorem sign_add (a b : Bit) :
    (if a + b = 0 then (1 : ℂ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp [h11]

/-- The product of support Hadamards depends only on the support parity. -/
theorem prod_hadamard {V : Type*} (S : Finset V) (b : V → Bit) (s : Bit) :
    ∏ j ∈ S, hadamard s (b j) =
      (if s = 0 then 1 else if parity S b = 0 then 1 else -1) /
        (Real.sqrt 2 : ℂ) ^ S.card := by
  classical
  rcases bit_cases s with rfl | rfl
  · simp [hadamard_zero_left]
  · simp only [hadamard_one_left, one_ne_zero, ite_false, Finset.prod_div_distrib,
      Finset.prod_const]
    congr 1
    unfold parity
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, sign_add, ih]

/-- The axel/leaf sum of the contract, with every normalized H entry present. -/
theorem axel_leaf_sum {V : Type*} (S : Finset V) (b : V → Bit) (α : ℝ) :
    ∑ s : Bit, ∑ t : Bit, phaseFactor α t * hadamard s t * ∏ j ∈ S, hadamard s (b j) =
      gadgetFactor S.card * phaseFactor α (parity S b) := by
  have hg : gadgetFactor S.card = (Real.sqrt 2 : ℂ) / (Real.sqrt 2 : ℂ) ^ S.card := by
    rw [gadgetFactor, zpow_sub₀ sqrt_two_ne_zero, zpow_one, zpow_natCast]
  have h2 := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  simp only [prod_hadamard, sum_bit, hg, hadamard_zero_left, hadamard_one_left]
  rcases bit_cases (parity S b) with hp | hp <;>
    simp only [hp, phaseFactor, ite_true, one_ne_zero, ite_false] <;> field_simp
  · linear_combination (-1 : ℂ) * h2
  · linear_combination (-Complex.exp (Real.pi * α * Complex.I)) * h2

/-- Two equal-support gadget factors multiply to one, leaving one extra normalization. -/
theorem gadget_factor_fusion {V : Type*} (S : Finset V) (b : V → Bit) (α β : ℝ) :
    (gadgetFactor S.card * phaseFactor α (parity S b)) *
        (gadgetFactor S.card * phaseFactor β (parity S b)) =
      gadgetFactor S.card *
        (gadgetFactor S.card * phaseFactor (α + β) (parity S b)) := by
  rw [← phaseFactor_mul]
  ring

/-- `sqrt(2)^(2(1-k))`, the factor when both pairs disappear. -/
theorem gadgetFactor_sq (k : ℕ) :
    gadgetFactor k * gadgetFactor k = (Real.sqrt 2 : ℂ) ^ (2 * (1 - (k : ℤ))) := by
  rw [gadgetFactor, ← zpow_add₀ sqrt_two_ne_zero]
  congr 1
  ring

namespace Diagram

-- One equality decision for vertices and nested subtypes, taken from their order.
attribute [local instance 2000] LinearOrder.toDecidableEq

variable {V : Type*} [Fintype V] [LinearOrder V] {m n : ℕ}

/-- The recognized form: zero-phase axel `a`, degree-one leaf `l`, exact nonempty support
`S`, and no boundary attachment on the pair. The leaf phase is unrestricted here. -/
structure IsGadget (D : Diagram V m n) (a l : V) (S : Finset V) : Prop where
  axel_phase : D.phase a = 0
  leaf_adj : ∀ w, D.graph.Adj l w ↔ w = a
  axel_adj : ∀ w, D.graph.Adj a w ↔ w = l ∨ w ∈ S
  leaf_not_mem : l ∉ S
  support_nonempty : S.Nonempty
  output_free : ∀ i, D.output i ≠ a ∧ D.output i ≠ l
  input_free : ∀ i, D.input i ≠ a ∧ D.input i ≠ l

/-- Vertices other than a given pair. -/
abbrev Rest (a l : V) := {v : V // v ≠ a ∧ v ≠ l}

/-- Delete an axel/leaf pair, keeping all other data and the boundary order. -/
def remove (D : Diagram V m n) {a l : V} {S : Finset V} (h : D.IsGadget a l S) :
    Diagram (Rest a l) m n where
  graph := D.graph.comap Subtype.val
  phase v := D.phase v
  output i := ⟨D.output i, h.output_free i⟩
  input i := ⟨D.input i, h.input_free i⟩
  scalar := D.scalar

omit [Fintype V] [LinearOrder V] in
theorem IsGadget.axel_ne_leaf {D : Diagram V m n} {a l : V} {S : Finset V}
    (h : D.IsGadget a l S) : a ≠ l :=
  ((h.axel_adj l).2 (Or.inl rfl)).ne

omit [Fintype V] [LinearOrder V] in
theorem IsGadget.axel_not_mem {D : Diagram V m n} {a l : V} {S : Finset V}
    (h : D.IsGadget a l S) : a ∉ S := fun ha =>
  D.graph.irrefl ((h.axel_adj a).2 (Or.inr ha))

omit [Fintype V] [LinearOrder V] in
/-- Distinct leaves with equal support have disjoint axel/leaf pairs, also disjoint
from the support. -/
theorem IsGadget.disjoint {D : Diagram V m n} {a l a' l' : V} {S : Finset V}
    (h : D.IsGadget a l S) (h' : D.IsGadget a' l' S) (hl : l ≠ l') :
    [a, l, a', l'].Nodup ∧ ∀ v ∈ [a, l, a', l'], v ∉ S := by
  have axels : a ≠ a' := by
    rintro rfl
    rcases (h'.axel_adj l).1 ((h.axel_adj l).2 (Or.inl rfl)) with e | e
    · exact hl e
    · exact h.leaf_not_mem e
  have cross {a l a' l' : V} (h : D.IsGadget a l S) (h' : D.IsGadget a' l' S) : a ≠ l' := by
    rintro rfl
    obtain ⟨j, hj⟩ := h.support_nonempty
    have e1 := (h'.leaf_adj j).1 ((h.axel_adj j).2 (Or.inr hj))
    have e2 := (h'.leaf_adj l).1 ((h.axel_adj l).2 (Or.inl rfl))
    exact h.leaf_not_mem (e2.trans e1.symm ▸ hj)
  have h1 := cross h h'
  have h2 := cross h' h
  have h3 := h.axel_ne_leaf
  have h4 := h'.axel_ne_leaf
  constructor
  · simp [axels, h1, h2.symm, h3, h4, hl]
  · simp [h.axel_not_mem, h.leaf_not_mem, h'.axel_not_mem, h'.leaf_not_mem]

omit [Fintype V] in
/-- After deleting one pair, the other gadget is still recognized with the same support. -/
theorem IsGadget.after_remove {D : Diagram V m n} {a l a' l' : V} {S : Finset V}
    (h : D.IsGadget a l S) (h' : D.IsGadget a' l' S) (hl : l ≠ l') :
    (D.remove h').IsGadget
      ⟨a, by have := (h.disjoint h' hl).1; simp at this; tauto⟩
      ⟨l, by have := (h.disjoint h' hl).1; simp at this; tauto⟩
      (S.subtype fun v => v ≠ a' ∧ v ≠ l') where
  axel_phase := h.axel_phase
  leaf_adj w := by simp [remove, h.leaf_adj, Subtype.ext_iff]
  axel_adj w := by simp [remove, h.axel_adj, Subtype.ext_iff]
  leaf_not_mem := by simp [h.leaf_not_mem]
  support_nonempty := by
    obtain ⟨j, hj⟩ := h.support_nonempty
    exact ⟨⟨j, fun e => h'.axel_not_mem (e ▸ hj), fun e => h'.leaf_not_mem (e ▸ hj)⟩,
      by simpa using hj⟩
  output_free i := by simpa [remove, Subtype.ext_iff] using h.output_free i
  input_free i := by simpa [remove, Subtype.ext_iff] using h.input_free i

theorem prod_split_pair {a l : V} (hal : a ≠ l) (g : V → ℂ) :
    ∏ v, g v = g a * g l * ∏ v : Rest a l, g v := by
  have hs : (univ : Finset V) = insert a (insert l (univ.filter fun v => v ≠ a ∧ v ≠ l)) := by
    ext v
    simp
    tauto
  rw [hs, Finset.prod_insert (by simp [hal]), Finset.prod_insert (by simp),
    Finset.prod_subtype (univ.filter fun v => v ≠ a ∧ v ≠ l) (p := fun v => v ≠ a ∧ v ≠ l)
      (by simp) g, mul_assoc]

/-- Split the unordered pair product at the two deleted vertices. -/
theorem pairs_split {a l : V} (hal : a ≠ l) (f : V → V → ℂ) (hf : ∀ u v, f u v = f v u) :
    (∏ u, ∏ v, if u < v then f u v else 1) =
      f a l * (∏ v : Rest a l, f a v) * (∏ v : Rest a l, f l v) *
        ∏ u : Rest a l, ∏ v : Rest a l, if u < v then f u v else 1 := by
  have join (z v : V) (hz : v ≠ z) :
      (if z < v then f z v else 1) * (if v < z then f v z else 1) = f z v := by
    rcases lt_or_gt_of_ne hz with h | h
    · simp [h, h.not_gt, hf v z]
    · simp [h, h.not_gt]
  have ha : (∏ v : Rest a l, f a v) =
      (∏ v : Rest a l, if a < v.1 then f a v else 1) *
        ∏ v : Rest a l, if v.1 < a then f v a else 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => (join a v v.2.1).symm
  have hl : (∏ v : Rest a l, f l v) =
      (∏ v : Rest a l, if l < v.1 then f l v else 1) *
        ∏ v : Rest a l, if v.1 < l then f v l else 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => (join l v v.2.2).symm
  rw [prod_split_pair hal]
  simp_rw [prod_split_pair hal (fun v => if _ < v then f _ v else 1),
    Finset.prod_mul_distrib]
  rw [ha, hl]
  conv_rhs => rw [← join a l hal.symm]
  simp only [lt_self_iff_false, ite_false, Subtype.coe_lt_coe]
  ring

/-- Reindex a spider-bit sum by the deleted pair and the remaining vertices. -/
theorem sum_split_pair {a l : V} (hal : a ≠ l) (F : (Rest a l → Bit) → Bit → Bit → ℂ) :
    ∑ b : V → Bit, F (fun v => b v) (b a) (b l) = ∑ c, ∑ s, ∑ t, F c s t := by
  let e : (V → Bit) ≃ (Rest a l → Bit) × Bit × Bit :=
    { toFun := fun b => (fun v => b v, b a, b l)
      invFun := fun q v =>
        if h : v = a then q.2.1 else if h' : v = l then q.2.2 else q.1 ⟨v, h, h'⟩
      left_inv := fun b => by
        funext v
        by_cases h : v = a
        · simp [h]
        · by_cases h' : v = l
          · subst h'
            simp [h]
          · simp [h, h']
      right_inv := fun q => by
        refine Prod.ext (funext fun v => ?_) (Prod.ext ?_ ?_)
        · simp [v.2.1, v.2.2]
        · simp
        · simp [hal.symm] }
  have hr : ∑ c, ∑ s, ∑ t, F c s t =
      ∑ q : (Rest a l → Bit) × Bit × Bit, F q.1 q.2.1 q.2.2 := by
    simp only [Fintype.sum_prod_type]
  rw [hr]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

omit [Fintype V] [LinearOrder V] in
theorem link_symm (D : Diagram V m n) (b : V → Bit) (u v : V) :
    D.link b u v = D.link b v u := by
  by_cases h : D.graph.Adj u v
  · simp only [link, ite_eq_left h, ite_eq_left h.symm]
    exact hadamard_symm _ _
  · simp only [link, ite_eq_right h, ite_eq_right fun e => h (D.graph.adj_symm e)]

/-- A summand does not depend on the scalar of its diagram. -/
theorem term_congr {D E : Diagram V m n} (graph : D.graph = E.graph)
    (output : D.output = E.output) (input : D.input = E.input) (phase : D.phase = E.phase)
    (x : Fin m → Bit) (y : Fin n → Bit) (b : V → Bit) : D.term x y b = E.term x y b := by
  cases D
  cases E
  cases graph
  cases output
  cases input
  cases phase
  rfl

/-- Support vertices, seen as vertices that remain. -/
abbrev restSupport (a l : V) (S : Finset V) : Finset (Rest a l) :=
  S.subtype fun v => v ≠ a ∧ v ≠ l

omit [Fintype V] in
theorem IsGadget.card_restSupport {D : Diagram V m n} {a l : V} {S : Finset V}
    (h : D.IsGadget a l S) : (restSupport a l S).card = S.card := by
  rw [Finset.card_subtype, Finset.filter_true_of_mem]
  exact fun v hv => ⟨fun e => h.axel_not_mem (e ▸ hv), fun e => h.leaf_not_mem (e ▸ hv)⟩

/-- Factor the two deleted spiders and their edges out of a summand. -/
theorem term_split (D : Diagram V m n) {a l : V} {S : Finset V} (h : D.IsGadget a l S)
    (x : Fin m → Bit) (y : Fin n → Bit) (b : V → Bit) :
    D.term x y b = (D.remove h).term x y (fun v => b v) *
      (phaseFactor (D.phase l) (b l) * hadamard (b a) (b l) *
        ∏ j ∈ restSupport a l S, hadamard (b a) (b j)) := by
  have hal := h.axel_ne_leaf
  have e1 : D.link b a l = hadamard (b a) (b l) := by
    simp [link, h.axel_adj]
  have e2 : ∏ v : Rest a l, D.link b l v = 1 :=
    Finset.prod_eq_one fun v _ => by simp [link, h.leaf_adj, v.2.1]
  have e3 : ∏ v : Rest a l, D.link b a v =
      ∏ j ∈ restSupport a l S, hadamard (b a) (b j) := by
    have hs : restSupport a l S = univ.filter fun v : Rest a l => v.1 ∈ S := by
      ext v
      simp
    rw [hs, Finset.prod_filter]
    refine Finset.prod_congr rfl fun v _ => ?_
    simp [link, h.axel_adj, v.2.2]
  have e4 (u v : Rest a l) : (D.remove h).link (fun v => b v) u v = D.link b u v := by
    have ha : (D.remove h).graph.Adj u v ↔ D.graph.Adj u v := Iff.rfl
    unfold link
    by_cases h0 : D.graph.Adj u v
    · rw [ite_eq_left (ha.2 h0), ite_eq_left h0]
    · rw [ite_eq_right (mt ha.1 h0), ite_eq_right h0]
  unfold term
  simp only [e4]
  rw [prod_split_pair hal, pairs_split hal (D.link b) (D.link_symm b), e1, e2, e3,
    h.axel_phase, phaseFactor_zero]
  simp only [remove]
  ring_nf
  rfl

/-- Eliminate one gadget from the complete sum, under any weight on the other bits. -/
theorem sum_remove (D : Diagram V m n) {a l : V} {S : Finset V} (h : D.IsGadget a l S)
    (x : Fin m → Bit) (y : Fin n → Bit) (w : (Rest a l → Bit) → ℂ) :
    ∑ b : V → Bit, D.term x y b * w (fun v => b v) =
      gadgetFactor S.card * ∑ c, (D.remove h).term x y c * w c *
        phaseFactor (D.phase l) (parity (restSupport a l S) c) := by
  simp_rw [D.term_split h]
  rw [sum_split_pair h.axel_ne_leaf fun c s t =>
    (D.remove h).term x y c * (phaseFactor (D.phase l) t * hadamard s t *
      ∏ j ∈ restSupport a l S, hadamard s (c j)) * w c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [axel_leaf_sum, h.card_restSupport]
  ring

section Fusion

variable {D : Diagram V m n} {a l a' l' : V} {S : Finset V}

/-- Nonzero-sum result: delete the second pair, store `γ` on the retained leaf and
multiply the scalar by `sqrt(2)^(1-|S|)`. -/
noncomputable def fuse (_ : D.IsGadget a l S) (h' : D.IsGadget a' l' S) (γ : ℝ) :
    Diagram (Rest a' l') m n :=
  { D.remove h' with
    phase := fun v => if v.1 = l then γ else D.phase v
    scalar := D.scalar * gadgetFactor S.card }

/-- Zero-sum result: delete both pairs and multiply by `sqrt(2)^(2(1-|S|))`. -/
noncomputable def cancel (h : D.IsGadget a l S) (h' : D.IsGadget a' l' S) (hl : l ≠ l') :=
  { (D.remove h').remove (h.after_remove h' hl) with
    scalar := D.scalar * (Real.sqrt 2 : ℂ) ^ (2 * (1 - (S.card : ℤ))) }

omit [Fintype V] in
/-- The retained pair is still a gadget with the same support after fusion. -/
theorem fuse_isGadget (h : D.IsGadget a l S) (h' : D.IsGadget a' l' S) (hl : l ≠ l')
    (γ : ℝ) :
    (fuse h h' γ).IsGadget
      ⟨a, by have := (h.disjoint h' hl).1; simp at this; tauto⟩
      ⟨l, by have := (h.disjoint h' hl).1; simp at this; tauto⟩ (restSupport a' l' S) :=
  { h.after_remove h' hl with
    axel_phase := by simp [fuse, h.axel_ne_leaf, h.axel_phase] }

/-- Both gadgets eliminated from the source sum. -/
theorem sum_two_gadgets (h : D.IsGadget a l S) (h' : D.IsGadget a' l' S) (hl : l ≠ l')
    (x : Fin m → Bit) (y : Fin n → Bit) :
    ∑ b, D.term x y b = gadgetFactor S.card * (gadgetFactor S.card *
      ∑ c, ((D.remove h').remove (h.after_remove h' hl)).term x y c *
        phaseFactor (D.phase l + D.phase l')
          (parity (restSupport _ _ (restSupport a' l' S)) c)) := by
  have g := h.after_remove h' hl
  have hp (c : Rest a' l' → Bit) : parity (restSupport a' l' S) c =
      parity (restSupport ⟨a, by have := (h.disjoint h' hl).1; simp at this; tauto⟩
        ⟨l, by have := (h.disjoint h' hl).1; simp at this; tauto⟩ (restSupport a' l' S))
        (fun v => c v) := by
    unfold parity restSupport
    rw [Finset.sum_subtype_of_mem (fun v => c v)]
    exact fun v hv => ⟨fun e => g.axel_not_mem (e ▸ hv), fun e => g.leaf_not_mem (e ▸ hv)⟩
  have s1 := D.sum_remove h' x y fun _ => 1
  simp only [mul_one] at s1
  rw [s1]
  simp_rw [hp]
  have s2 := (D.remove h').sum_remove g x y fun c =>
    phaseFactor (D.phase l') (parity (restSupport _ _ (restSupport a' l' S)) c)
  rw [s2, h'.card_restSupport]
  simp_rw [← phaseFactor_mul, mul_assoc, mul_comm (phaseFactor (D.phase l') _)]
  rfl

/-- **Equal-support fusion.** The complete tensors agree exactly, scalar included, for an
arbitrary surrounding diagram and every ordered boundary assignment. The stored phase may
be any representative of the sum modulo two. -/
theorem equal_support_fusion (h : D.IsGadget a l S) (h' : D.IsGadget a' l' S)
    (hl : l ≠ l') (γ : ℝ) (k : ℤ) (hγ : γ = D.phase l + D.phase l' + 2 * k) :
    (fuse h h' γ).tensor = D.tensor := by
  funext x y
  have g := fuse_isGadget h h' hl γ
  have s := (fuse h h' γ).sum_remove g x y fun _ => 1
  simp only [mul_one] at s
  rw [tensor_eq_sum_term, tensor_eq_sum_term, sum_two_gadgets h h' hl, s,
    h'.card_restSupport]
  have hph : (fuse h h' γ).phase ⟨l, by
      have := (h.disjoint h' hl).1; simp at this; tauto⟩ = γ := by simp [fuse]
  have ht (c) : ((fuse h h' γ).remove g).term x y c =
      ((D.remove h').remove (h.after_remove h' hl)).term x y c := by
    refine term_congr (by simp only [remove, fuse]) (by simp only [remove, fuse])
      (by simp only [remove, fuse]) (funext fun v => ?_) x y c
    have hv : v.1.1 ≠ l := fun e => v.2.2 (Subtype.ext e)
    simp [remove, fuse, hv]
  simp_rw [hph, ht, hγ, phaseFactor_add_two_mul]
  simp only [fuse]
  ring

/-- **Zero-sum cancellation.** If the phases sum to zero modulo two, deleting both pairs
with the doubled normalization factor preserves the complete tensor exactly. -/
theorem zero_sum_cancellation (h : D.IsGadget a l S) (h' : D.IsGadget a' l' S)
    (hl : l ≠ l') (k : ℤ) (h0 : D.phase l + D.phase l' = 2 * k) :
    (cancel h h' hl).tensor = D.tensor := by
  funext x y
  have hz (b : Bit) : phaseFactor (D.phase l + D.phase l') b = 1 := by
    rw [h0, ← zero_add (2 * (k : ℝ)), phaseFactor_add_two_mul, phaseFactor_zero]
  rw [tensor_eq_sum_term, tensor_eq_sum_term, sum_two_gadgets h h' hl]
  simp_rw [hz, mul_one]
  rw [← mul_assoc (gadgetFactor _), gadgetFactor_sq, ← mul_assoc]
  rfl

end Fusion

/-- The hypotheses are satisfiable: two gadgets on a boundary-attached support spider. -/
theorem gadget_pair_exists :
    ∃ D : Diagram (Fin 5) 1 1, D.IsGadget 1 2 {0} ∧ D.IsGadget 3 4 {0} ∧
      D.phase 2 = 1 / 4 ∧ D.phase 4 = 1 / 4 := by
  let e : List (Fin 5 × Fin 5) := [(1, 2), (2, 1), (1, 0), (0, 1), (3, 4), (4, 3), (3, 0), (0, 3)]
  refine ⟨{ graph := ⟨fun u v => (u, v) ∈ e, ⟨by decide⟩, ⟨by decide⟩⟩
            phase := ![0, 0, 1 / 4, 0, 1 / 4]
            output := fun _ => 0
            input := fun _ => 0
            scalar := 1 },
    ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩ <;>
    decide

end Diagram
end GeoZX.ZX
