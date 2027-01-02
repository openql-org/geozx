/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-/
import GeoZX.Synthesis

/-!
Soundness of Pauli webs, from docs/specifications/pauli-web.md, for diagrams with spiders of
both colors, parallel edges and self-loops. An operator `(x, z)` on legs sends a function `f`
of leg bits to `sign (z . b) * f (b + x)`.
-/

open Finset Matrix

namespace GeoZX.ZX

/-- Spiders `V`, edges `E` with the ends `(e, false)` and `(e, true)`, and ordered or unordered
boundary legs `B`. Each boundary leg belongs to a spider. -/
structure WebDiagram (V E B : Type*) where
  green : V → Bool
  phase : V → ℝ
  site : (E × Bool) ⊕ B → V
  hEdge : E → Bool
  scalar : ℂ

namespace WebDiagram

variable {V E B : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype B]

/-- The tensor of a spider of either color. -/
noncomputable def spider {ι : Type*} [Fintype ι] (green : Bool) (α : ℝ) (b : ι → Bit) : ℂ :=
  if green then zSpider α b else xSpider α b

/-- A Plain or normalized Hadamard edge. -/
noncomputable def wire (h : Bool) (a b : Bit) : ℂ :=
  if h then hadamard a b else if a = b then 1 else 0

noncomputable def nodes (D : WebDiagram V E B) (b : (E × Bool) ⊕ B → Bit) : ℂ :=
  ∏ v, spider (D.green v) (D.phase v) fun l : {l // D.site l = v} => b l.1

noncomputable def wires (D : WebDiagram V E B) (d : E × Bool → Bit) : ℂ :=
  ∏ e, wire (D.hEdge e) (d (e, false)) (d (e, true))

/-- The contraction with the Pauli error `(fx, fz)` on edge ends. -/
noncomputable def errorTensor (D : WebDiagram V E B) (fx fz : E × Bool → Bit) (y : B → Bit) : ℂ :=
  D.scalar * ∑ d : E × Bool → Bit,
    D.nodes (Sum.elim d y) * (sign (fz ⬝ᵥ d) * D.wires (d + fx))

/-- One bit per edge end, all spiders and all edges. -/
noncomputable def tensor (D : WebDiagram V E B) (y : B → Bit) : ℂ :=
  D.scalar * ∑ d : E × Bool → Bit, D.nodes (Sum.elim d y) * D.wires d

theorem errorTensor_zero (D : WebDiagram V E B) (y : B → Bit) :
    D.errorTensor 0 0 y = D.tensor y := by
  simp [errorTensor, tensor, sign_zero]

/-! ### Node and edge rules -/

/-- `exp(iπk/2)` for a spider with its own color on all legs, times the reordering sign for X. -/
noncomputable def nodeFactor (green : Bool) (s : Bit) (k : ℕ) : ℂ :=
  if s = 0 then 1 else if green then unitPhase (k / 2) else sign k * unitPhase (k / 2)

theorem unitPhase_half_sq (k : ℕ) : unitPhase (k / 2) * unitPhase (k / 2) = sign k := by
  have h := phaseFactor_intCast k 1
  rw [← unitPhase_add, add_halves, unitPhase]
  simpa using h

/-- A Z spider with X on all legs or none, and a parity of Z factors fixed by its phase. -/
theorem z_spider_rule {ι : Type*} [Fintype ι] (α : ℝ) (s : Bit) (k : ℕ)
    (hα : s = 1 → α = k / 2) (z b : ι → Bit) (hz : ∑ i, z i = s * k) :
    sign (z ⬝ᵥ b) * zSpider α (fun i => b i + s) = nodeFactor true s k * zSpider α b := by
  have flip : ∀ x : Bit, (x + 1 = 0 ↔ x = 1) ∧ (x + 1 = 1 ↔ x = 0) := by decide
  have zeros (h : ∀ i, b i = 0) : z ⬝ᵥ b = 0 := by simp [dotProduct, h]
  have ones (h : ∀ i, b i = 1) : z ⬝ᵥ b = s * k := by simp [dotProduct, h, hz]
  rcases bit_cases s with rfl | rfl
  · simp only [add_zero, nodeFactor, ite_true, one_mul, zSpider]
    by_cases h0 : ∀ i, b i = 0
    · rw [zeros h0, sign_zero, one_mul]
    · by_cases h1 : ∀ i, b i = 1
      · rw [ones h1, zero_mul, sign_zero, one_mul]
      · simp [h0, h1]
  · have sq := unitPhase_half_sq k
    have hα := hα rfl
    simp only [zSpider, (flip _).1, (flip _).2, nodeFactor, one_ne_zero, ite_false, ite_true,
      ← unitPhase_eq, hα]
    rw [mul_add, mul_add]
    have first : sign (z ⬝ᵥ b) * (if ∀ i, b i = 1 then (1 : ℂ) else 0) =
        unitPhase (k / 2) * if ∀ i, b i = 1 then unitPhase (k / 2) else 0 := by
      split_ifs with h
      · rw [ones h, one_mul, mul_one, sq]
      · simp
    have second : sign (z ⬝ᵥ b) * (if ∀ i, b i = 0 then unitPhase (k / 2) else 0) =
        unitPhase (k / 2) * if ∀ i, b i = 0 then (1 : ℂ) else 0 := by
      split_ifs with h
      · rw [zeros h, sign_zero, one_mul, mul_one]
      · simp
    rw [first, second, add_comm]

/-- An X spider satisfies the same rule with X and Z exchanged. -/
theorem x_spider_rule {ι : Type*} [Fintype ι] (α : ℝ) (s : Bit) (k : ℕ)
    (hα : s = 1 → α = k / 2) (x b : ι → Bit) (hx : ∑ i, x i = s * k) :
    sign (∑ i, s * b i) * xSpider α (fun i => b i + x i) =
      nodeFactor false s k * xSpider α b := by
  have e (c : Bit) : (if c = 0 then (1 : ℂ) else -1) = sign c := rfl
  simp only [xSpider, Finset.sum_add_distrib, hx, ← Finset.mul_sum, e, ← unitPhase_eq]
  generalize ∑ i, b i = u
  rcases bit_cases s with rfl | rfl
  · simp [nodeFactor, sign_zero]
  · have sq := unitPhase_half_sq k
    have ss := sign_mul_self k
    rw [hα rfl]
    simp only [nodeFactor, one_ne_zero, ite_false, one_mul, Bool.false_eq_true, sign_add_eq]
    have su := sign_mul_self u
    rw [mul_div_assoc', mul_div_assoc']
    congr 1
    linear_combination (sign k * unitPhase (k / 2)) * su - sign u * ss - (sign u * sign k) * sq

/-- The order sign of an H edge. -/
noncomputable def edgeFactor (h : Bool) (x y : Bit) : ℂ := if h then sign (x * y) else 1

/-- The axes at the two ends agree on a Plain edge and exchange X and Z on an H edge. -/
def EdgeRule (h : Bool) (x z x' z' : Bit) : Prop :=
  if h then x = z' ∧ z = x' else x = x' ∧ z = z'

/-- Flips at both ends of an edge that satisfy the edge rule become signs and a factor. -/
theorem wire_rule (h : Bool) (x z x' z' a b : Bit) (r : EdgeRule h x z x' z') :
    wire h (a + x) (b + x') = edgeFactor h x x' * sign (z * a + z' * b) * wire h a b := by
  cases h with
  | false =>
    obtain ⟨rfl, rfl⟩ := r
    have two : ∀ z a : Bit, z * a + z * a = 0 := by decide
    simp only [wire, edgeFactor, Bool.false_eq_true, ite_false, add_left_inj, one_mul]
    split_ifs with h
    · rw [h, two, sign_zero, one_mul]
    · simp
  | true =>
    obtain ⟨rfl, rfl⟩ := r
    have e : (a + x) * (b + z) = x * z + (z * a + x * b) + a * b := by ring
    simp only [wire, edgeFactor, ite_true, hadamard_eq_sign, e, sign_add_eq]
    ring

/-! ### Webs -/

/-- Axes on all legs that every spider fixes. `fired` marks spiders with their own color on all
legs; such spiders have the phase `turns / 2`. -/
structure NodeWeb (D : WebDiagram V E B) where
  x : (E × Bool) ⊕ B → Bit
  z : (E × Bool) ⊕ B → Bit
  fired : V → Bit
  turns : V → ℕ
  phase : ∀ v, fired v = 1 → D.phase v = turns v / 2
  own : ∀ l, (if D.green (D.site l) then x l else z l) = fired (D.site l)
  other : ∀ v, ∑ l : {l // D.site l = v}, (if D.green v then z l.1 else x l.1) =
    fired v * turns v

/-- Axes on edge ends that every edge fixes. -/
structure EdgeWeb (D : WebDiagram V E B) where
  x : E × Bool → Bit
  z : E × Bool → Bit
  rule : ∀ e, EdgeRule (D.hEdge e) (x (e, false)) (z (e, false)) (x (e, true)) (z (e, true))

noncomputable def NodeWeb.factor {D : WebDiagram V E B} (N : D.NodeWeb) : ℂ :=
  ∏ v, nodeFactor (D.green v) (N.fired v) (N.turns v)

noncomputable def EdgeWeb.factor {D : WebDiagram V E B} (W : D.EdgeWeb) : ℂ :=
  ∏ e, edgeFactor (D.hEdge e) (W.x (e, false)) (W.x (e, true))

omit [DecidableEq E] in
theorem NodeWeb.nodes_shift {D : WebDiagram V E B} (N : D.NodeWeb) (b : (E × Bool) ⊕ B → Bit) :
    sign (N.z ⬝ᵥ b) * D.nodes (b + N.x) = N.factor * D.nodes b := by
  have split : sign (N.z ⬝ᵥ b) = ∏ v, sign (∑ l : {l // D.site l = v}, N.z l.1 * b l.1) := by
    rw [← sign_sum, dotProduct, ← Fintype.sum_fiberwise D.site]
  rw [split, nodes, nodes, factor, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have own (l : {l // D.site l = v}) := N.own l.1
  have other := N.other v
  have phase := N.phase v
  cases h : D.green v with
  | true =>
    simp only [h, ite_true] at other
    have e (l : {l // D.site l = v}) : N.x l.1 = N.fired v := by
      simpa [l.2, h] using own l
    simp only [spider, ite_true, Pi.add_apply, e]
    exact z_spider_rule _ _ _ phase _ _ other
  | false =>
    simp only [h, Bool.false_eq_true, ite_false] at other
    have e (l : {l // D.site l = v}) : N.z l.1 = N.fired v := by
      simpa [l.2, h] using own l
    simp only [spider, Bool.false_eq_true, ite_false, Pi.add_apply, e]
    exact x_spider_rule _ _ _ phase _ _ other

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype B] in
theorem EdgeWeb.wires_shift {D : WebDiagram V E B} (W : D.EdgeWeb) (d : E × Bool → Bit) :
    D.wires (d + W.x) = W.factor * sign (W.z ⬝ᵥ d) * D.wires d := by
  have split : sign (W.z ⬝ᵥ d) =
      ∏ e, sign (W.z (e, false) * d (e, false) + W.z (e, true) * d (e, true)) := by
    rw [← sign_sum, dotProduct, Fintype.sum_prod_type]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by rw [Fintype.sum_bool, add_comm]
  rw [split, wires, wires, factor, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => wire_rule _ _ _ _ _ _ _ (W.rule e)

/-- **Moving errors.** Where the axes of the spiders and of the edges differ, they create an
error; everything else becomes an operator on the boundary. -/
theorem move_errors (D : WebDiagram V E B) (N : D.NodeWeb) (W : D.EdgeWeb)
    (fx fz : E × Bool → Bit) (y : B → Bit) :
    sign ((N.z ∘ Sum.inr) ⬝ᵥ y) * D.errorTensor fx fz (y + N.x ∘ Sum.inr) =
      N.factor * W.factor *
        sign (fz ⬝ᵥ (N.x ∘ Sum.inl) + W.z ⬝ᵥ (fx + (N.x ∘ Sum.inl + W.x))) *
        D.errorTensor (fx + (N.x ∘ Sum.inl + W.x)) (fz + (N.z ∘ Sum.inl + W.z)) y := by
  obtain ⟨xi, hx⟩ : ∃ xi, xi = N.x ∘ Sum.inl := ⟨_, rfl⟩
  obtain ⟨zi, hz⟩ : ∃ zi, zi = N.z ∘ Sum.inl := ⟨_, rfl⟩
  have re := Equiv.sum_comp (Equiv.addRight xi) fun d : E × Bool → Bit =>
    D.nodes (Sum.elim d (y + N.x ∘ Sum.inr)) * (sign (fz ⬝ᵥ d) * D.wires (d + fx))
  rw [← hx, ← hz, errorTensor, ← re, errorTensor]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Equiv.coe_addRight]
  have shift : (Sum.elim (d + xi) (y + N.x ∘ Sum.inr) : (E × Bool) ⊕ B → Bit) =
      Sum.elim d y + N.x := by
    rw [hx]
    funext l
    cases l <;> rfl
  have two : ∀ a : Bit, a + a = 0 := by decide
  have ends : d + xi + fx = (d + (fx + (xi + W.x))) + W.x := by
    funext i
    simp only [Pi.add_apply]
    linear_combination -two (W.x i)
  have dots : N.z ⬝ᵥ Sum.elim d y = zi ⬝ᵥ d + (N.z ∘ Sum.inr) ⬝ᵥ y := by
    simp [dotProduct, Fintype.sum_sum_type, hz]
  have node := N.nodes_shift (Sum.elim d y)
  rw [dots, sign_add_eq] at node
  rw [shift, ends, W.wires_shift]
  simp only [dotProduct_add, add_dotProduct, sign_add_eq] at node ⊢
  have s := sign_mul_self (zi ⬝ᵥ d)
  linear_combination (D.scalar * sign (zi ⬝ᵥ d) * W.factor * sign (fz ⬝ᵥ d) * sign (fz ⬝ᵥ xi) *
      sign (W.z ⬝ᵥ d) * sign (W.z ⬝ᵥ fx) * sign (W.z ⬝ᵥ xi) * sign (W.z ⬝ᵥ W.x) *
      D.wires (d + (fx + (xi + W.x)))) * node -
    (D.scalar * sign ((N.z ∘ Sum.inr) ⬝ᵥ y) * D.nodes (Sum.elim d y + N.x) * W.factor *
      sign (fz ⬝ᵥ d) * sign (fz ⬝ᵥ xi) * sign (W.z ⬝ᵥ d) * sign (W.z ⬝ᵥ fx) * sign (W.z ⬝ᵥ xi) *
      sign (W.z ⬝ᵥ W.x) * D.wires (d + (fx + (xi + W.x)))) * s

/-- A web has the same axes at the spiders and on the edges. -/
structure Web (D : WebDiagram V E B) extends NodeWeb D where
  rule : ∀ e, EdgeRule (D.hEdge e) (x (.inl (e, false))) (z (.inl (e, false)))
    (x (.inl (e, true))) (z (.inl (e, true)))

namespace Web

variable {D : WebDiagram V E B}

def edgeWeb (P : D.Web) : D.EdgeWeb := ⟨P.x ∘ Sum.inl, P.z ∘ Sum.inl, P.rule⟩

/-- The complete factor of the equation of a web. -/
noncomputable def factor (P : D.Web) : ℂ := P.toNodeWeb.factor * P.edgeWeb.factor

omit [Fintype E] [DecidableEq E] in
theorem bits_two (u : E × Bool → Bit) : u + u = 0 := by
  have two : ∀ a : Bit, a + a = 0 := by decide
  exact funext fun _ => two _

/-- With errors, the equation changes its sign if an odd number of them anticommute. -/
theorem sound_with_errors (P : D.Web) (fx fz : E × Bool → Bit) (y : B → Bit) :
    sign ((P.z ∘ Sum.inr) ⬝ᵥ y) * D.errorTensor fx fz (y + P.x ∘ Sum.inr) =
      P.factor * sign (fz ⬝ᵥ (P.x ∘ Sum.inl) + (P.z ∘ Sum.inl) ⬝ᵥ fx) *
        D.errorTensor fx fz y := by
  have h := D.move_errors P.toNodeWeb P.edgeWeb fx fz y
  simp only [edgeWeb, bits_two, add_zero] at h
  exact h

/-- **Stabilizers.** A web proves an exact equation between the diagram and itself with Pauli
operators on the boundary. -/
theorem sound (P : D.Web) (y : B → Bit) :
    sign ((P.z ∘ Sum.inr) ⬝ᵥ y) * D.tensor (y + P.x ∘ Sum.inr) = P.factor * D.tensor y := by
  have h := P.sound_with_errors 0 0 y
  simpa [errorTensor_zero, sign_zero] using h

/-- A detecting region has no axes on the boundary. -/
def Closed (P : D.Web) : Prop := P.x ∘ Sum.inr = 0 ∧ P.z ∘ Sum.inr = 0

/-- A region with a factor other than one proves that the diagram is zero. -/
theorem region_zero (P : D.Web) (c : P.Closed) (h : P.factor ≠ 1) : D.tensor = 0 := by
  funext y
  have e := P.sound y
  rw [c.1, c.2, zero_dotProduct, sign_zero, one_mul, add_zero] at e
  exact (mul_eq_zero.1 (show (P.factor - 1) * D.tensor y = 0 by linear_combination -e)).resolve_left
    (sub_ne_zero.2 h)

/-- **Syndrome.** If a region of factor one anticommutes with an odd number of errors, the
diagram with the errors is zero. -/
theorem syndrome_zero (P : D.Web) (c : P.Closed) (h : P.factor = 1) (fx fz : E × Bool → Bit)
    (odd : fz ⬝ᵥ (P.x ∘ Sum.inl) + (P.z ∘ Sum.inl) ⬝ᵥ fx = 1) : D.errorTensor fx fz = 0 := by
  funext y
  have e := P.sound_with_errors fx fz y
  rw [c.1, c.2, zero_dotProduct, sign_zero, one_mul, add_zero, h, odd, sign_one] at e
  change _ = (0 : ℂ)
  linear_combination e / 2

end Web

/-- The hypotheses can be met: two Z spiders joined by two Plain edges have a region of factor
one that detects a Z error on one edge. -/
theorem detecting_region_exists :
    ∃ (D : WebDiagram Bool Bool Empty) (P : D.Web) (fz : Bool × Bool → Bit),
      P.Closed ∧ P.factor = 1 ∧ D.errorTensor 0 fz = 0 := by
  let D : WebDiagram Bool Bool Empty :=
    ⟨fun _ => true, fun _ => 0, Sum.elim Prod.snd Empty.elim, fun _ => false, 1⟩
  let P : D.Web :=
    { x := fun _ => 1
      z := fun _ => 0
      fired := fun _ => 1
      turns := fun _ => 0
      phase := by simp [D]
      own := by simp [D]
      other := by simp [D]
      rule := by simp [D, EdgeRule] }
  have closed : P.Closed := ⟨funext fun b => b.elim, funext fun b => b.elim⟩
  have one : P.factor = 1 := by
    simp [Web.factor, NodeWeb.factor, EdgeWeb.factor, nodeFactor, edgeFactor, D, P,
      unitPhase_zero]
  refine ⟨D, P, Pi.single (false, false) 1, closed, one, P.syndrome_zero closed one _ _ ?_⟩
  simp [P]

end WebDiagram

end GeoZX.ZX
