/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-/
import GeoZX.Elimination
import Mathlib.Data.List.Sort

/-!
Soundness of focused XY generalized flow, from docs/specifications/gflow.md, for the
measurement model of docs/specifications/measurement-pattern.md.

A state assigns an amplitude to one bit per wire. Measurements are executed one at a time;
after each one, a Pauli correction acts on wires that are still unmeasured. The final theorem
says that every sequence of outcomes gives the source tensor exactly, scalar included.
-/

open Finset

namespace GeoZX.ZX

/-- Amplitudes over one bit per wire. -/
abbrev State (V : Type*) := (V → Bit) → ℂ

namespace Diagram

attribute [local instance 2000] LinearOrder.toDecidableEq
attribute [local instance] adjDecidable

variable {V : Type*} [Fintype V] [LinearOrder V] {m n : ℕ}

/-! ### Paulis and graph stabilizers -/

/-- The bit assignment that is one exactly on `S`. -/
def indicator (S : Finset V) (v : V) : Bit := if v ∈ S then 1 else 0

/-- X on every wire of `S`. -/
def pauliX (S : Finset V) (ψ : State V) : State V := fun b => ψ (b + indicator S)

/-- Z on every wire of `S`. -/
noncomputable def pauliZ (S : Finset V) (ψ : State V) : State V :=
  fun b => sign (∑ v ∈ S, b v) * ψ b

/-- Vertices with an odd number of neighbors in `S`. -/
noncomputable def oddNeighborhood (G : SimpleGraph V) (S : Finset V) : Finset V :=
  univ.filter fun v => Odd (S.filter fun w => G.Adj v w).card

/-- Sum of `b u * b v` over undirected edges. -/
noncomputable def edgeForm (G : SimpleGraph V) (b : V → Bit) : Bit :=
  ∑ u, ∑ v, if u < v then (if G.Adj u v then b u * b v else 0) else 0

theorem signs_eq_edgeForm (G : SimpleGraph V) (b : V → Bit) :
    signs G b = sign (edgeForm G b) := by
  simp only [signs, edgeForm, sign_sum, apply_ite sign, sign_zero]

theorem natCast_bit (k : ℕ) : (k : Bit) = if Odd k then 1 else 0 := by
  have two (r : Bit) : r + r = 0 := by revert r; decide
  rcases Nat.even_or_odd k with h | h
  · rw [ite_eq_right (Nat.not_odd_iff_even.2 h)]
    obtain ⟨r, rfl⟩ := h
    simp [two]
  · rw [ite_eq_left h]
    obtain ⟨r, rfl⟩ := h
    push_cast
    rw [two_mul, two, zero_add]

/-- Flipping the bits of `S` changes the edge form by the edges inside `S` and a linear term
on the odd neighborhood. -/
theorem edgeForm_add (G : SimpleGraph V) (S : Finset V) (b : V → Bit) :
    edgeForm G (b + indicator S) =
      edgeForm G b + edgeForm G (indicator S) + ∑ v ∈ oddNeighborhood G S, b v := by
  have cross : ∑ v ∈ oddNeighborhood G S, b v =
      ∑ u, ∑ v, if u < v then
        (if G.Adj u v then b u * indicator S v + indicator S u * b v else 0) else 0 := by
    have e1 : ∑ v ∈ oddNeighborhood G S, b v =
        ∑ u, ∑ v, if G.Adj u v then b u * indicator S v else 0 := by
      rw [oddNeighborhood, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      have e : (∑ v, if G.Adj u v then b u * indicator S v else 0) =
          b u * ((S.filter fun w => G.Adj u w).card : Bit) := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not
          univ (fun v => v ∈ S)]
        have z : (∑ v with ¬v ∈ S, if G.Adj u v then b u * indicator S v else 0) = 0 :=
          Finset.sum_eq_zero fun v hv => by simp [indicator, (Finset.mem_filter.1 hv).2]
        rw [z, add_zero]
        refine Finset.sum_congr (by ext; simp) fun v hv => ?_
        by_cases h : G.Adj u v <;> simp [indicator, hv, h]
      rw [e, natCast_bit]
      split_ifs <;> simp
    have e2 : (∑ u, ∑ v, if G.Adj u v then b u * indicator S v else 0) =
        (∑ u, ∑ v, if u < v then (if G.Adj u v then b u * indicator S v else 0) else 0) +
          ∑ u, ∑ v, if v < u then (if G.Adj u v then b u * indicator S v else 0) else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rcases lt_trichotomy u v with h | h | h
      · simp [h, h.not_gt]
      · simp [h]
      · simp [h, h.not_gt]
    rw [e1, e2, Finset.sum_comm (f := fun u v => if v < u then _ else _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : u < v
    · by_cases h' : G.Adj u v
      · simp [h, h', h'.symm, mul_comm]
      · have h'' : ¬G.Adj v u := fun e => h' e.symm
        simp [h, h', h'']
    · simp [h]
  rw [cross]
  simp only [edgeForm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : u < v
  · by_cases h' : G.Adj u v
    · simp only [h, h', ite_true, Pi.add_apply]
      ring
    · simp [h, h']
  · simp [h]

/-! ### Preparation, measurement and correction -/

/-- The factor `1/sqrt(2)`. -/
noncomputable def invSqrtTwo : ℂ := (Real.sqrt 2 : ℂ)⁻¹

/-- Input bits `y`, normalized `|+>` on every noninput, then CZ on every edge. -/
noncomputable def resource (D : Diagram V m n) (y : Fin n → Bit) : State V := fun b =>
  invSqrtTwo ^ (univ.filter fun v => ∀ i, D.input i ≠ v).card * signs D.graph b *
    ∏ i, if y i = b (D.input i) then (1 : ℂ) else 0

/-- Apply the bra `(<0| + (-1)^s exp(iπα) <1|) / sqrt(2)` on wire `u`. The result no longer
depends on that wire. -/
noncomputable def measure (α : ℝ) (u : V) (s : Bit) (ψ : State V) : State V := fun b =>
  invSqrtTwo * ∑ t : Bit, phaseFactor α t * sign (s * t) * ψ (Function.update b u t)

/-- Correction for outcome one at `u`: Z on the odd neighborhood other than `u`, then X on the
correction set, with the sign of the edges inside the correction set. -/
noncomputable def correct (D : Diagram V m n) (g : V → Finset V) (u : V) (ψ : State V) :
    State V := fun b =>
  sign (edgeForm D.graph (indicator (g u))) *
    pauliX (g u) (pauliZ ((oddNeighborhood D.graph (g u)).erase u) ψ) b

/-- Measure in list order; correct after each outcome one. -/
noncomputable def run (D : Diagram V m n) (g : V → Finset V) (s : V → Bit) :
    List V → State V → State V
  | [], ψ => ψ
  | u :: l, ψ =>
    run D g s l (if s u = 0 then measure (D.phase u) u 0 ψ
      else correct D g u (measure (D.phase u) u (s u) ψ))

/-- Measure in list order without corrections. -/
noncomputable def project (D : Diagram V m n) (s : V → Bit) : List V → State V → State V
  | [], ψ => ψ
  | u :: l, ψ => project D s l (measure (D.phase u) u (s u) ψ)

/-- Read ordered outputs, apply their remaining phases and restore the normalization
`scalar * sqrt(2)^(2|V| - n - m - E)`. -/
noncomputable def finish (D : Diagram V m n) (ψ : State V) (x : Fin m → Bit) : ℂ :=
  D.scalar * (Real.sqrt 2 : ℂ) ^
      (2 * (Fintype.card V : ℤ) - n - m - (edgeCount D.graph : ℤ)) *
    (∏ i, phaseFactor (D.phase (D.output i)) (x i)) * ψ (Function.extend D.output x 0)

/-! ### Flow -/

/-- Focused XY gflow. Layer zero is exactly the outputs; corrections avoid inputs, lie in
strictly smaller layers, and have odd neighborhood `{u}` among measured vertices. -/
structure IsGFlow (D : Diagram V m n) (layer : V → ℕ) (g : V → Finset V) : Prop where
  output_layer : ∀ v, layer v = 0 ↔ ∃ i, D.output i = v
  noninput : ∀ u, layer u ≠ 0 → ∀ v ∈ g u, ∀ i, D.input i ≠ v
  earlier : ∀ u, layer u ≠ 0 → ∀ v ∈ g u, layer v < layer u
  focused : ∀ u, layer u ≠ 0 → ∀ w, layer w ≠ 0 → (w ∈ oddNeighborhood D.graph (g u) ↔ w = u)

/-- Each measured vertex once, larger layers first; order inside a layer is free. -/
structure IsOrder (layer : V → ℕ) (l : List V) : Prop where
  nodup : l.Nodup
  complete : ∀ v, v ∈ l ↔ layer v ≠ 0
  sorted : l.Pairwise fun u v => layer v ≤ layer u

omit [Fintype V] in
theorem update_add_indicator (b : V → Bit) (S : Finset V) {u : V} (h : u ∉ S) (t : Bit) :
    Function.update (b + indicator S) u t = Function.update b u t + indicator S := by
  funext v
  by_cases hv : v = u
  · subst hv
    simp [indicator, h]
  · simp [hv]

/-- The graph stabilizer relation of a correction set. -/
def Stabilized (G : SimpleGraph V) (S : Finset V) (ψ : State V) : Prop :=
  ∀ b, ψ (b + indicator S) =
    sign (edgeForm G (indicator S)) * sign (∑ v ∈ oddNeighborhood G S, b v) * ψ b

/-- Correction sets that avoid inputs stabilize the resource, for any input. -/
theorem resource_stabilized (D : Diagram V m n) (y : Fin n → Bit) (S : Finset V)
    (h : ∀ v ∈ S, ∀ i, D.input i ≠ v) : Stabilized D.graph S (D.resource y) := by
  intro b
  have e (i : Fin n) : (b + indicator S) (D.input i) = b (D.input i) := by
    have : D.input i ∉ S := fun hv => h _ hv i rfl
    simp [indicator, this]
  simp only [resource, e, signs_eq_edgeForm, edgeForm_add, sign_add_eq]
  ring

omit [Fintype V] in
theorem sum_update_of_notMem (S : Finset V) (b : V → Bit) {u : V} (h : u ∉ S) (t : Bit) :
    ∑ v ∈ S, Function.update b u t v = ∑ v ∈ S, b v :=
  Finset.sum_congr rfl fun v hv => by
    rw [Function.update_of_ne]
    rintro rfl
    exact h hv

/-- Measuring a wire outside a stabilizer keeps that stabilizer. -/
theorem Stabilized.measure {G : SimpleGraph V} {S : Finset V} {ψ : State V}
    (h : Stabilized G S ψ) (α : ℝ) (s : Bit) {u : V} (hu : u ∉ S)
    (ho : u ∉ oddNeighborhood G S) : Stabilized G S (Diagram.measure α u s ψ) := by
  intro b
  simp only [Diagram.measure, update_add_indicator b S hu, h (Function.update b u _),
    sum_update_of_notMem _ b ho, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- One corrected outcome equals outcome zero exactly, including its phase. -/
theorem correct_measure (D : Diagram V m n) (g : V → Finset V) {u : V} {ψ : State V} (α : ℝ)
    (h : Stabilized D.graph (g u) ψ) (hu : u ∉ g u)
    (ho : u ∈ oddNeighborhood D.graph (g u)) :
    correct D g u (measure α u 1 ψ) = measure α u 0 ψ := by
  funext b
  set S := g u
  set O := (oddNeighborhood D.graph S).erase u with hO
  have huO : u ∉ O := by simp [hO]
  have back : b + indicator S + indicator S = b := by
    funext v
    have two : ∀ x y : Bit, x + y + y = x := by decide
    simp [two]
  -- Outcome one on the shifted state, expressed by the stabilizer.
  have key (c : V → Bit) (t : Bit) : sign t * ψ (Function.update c u t) =
      sign (edgeForm D.graph (indicator S)) * sign (∑ v ∈ O, c v) *
        ψ (Function.update (c + indicator S) u t) := by
    rw [update_add_indicator c S hu, h, ← Finset.add_sum_erase _ _ ho, ← hO,
      sum_update_of_notMem O c huO, Function.update_self, sign_add_eq]
    have s1 := sign_mul_self (edgeForm D.graph (indicator S))
    have s2 := sign_mul_self (∑ v ∈ O, c v)
    linear_combination (-(sign t * ψ (Function.update c u t)) *
      (sign (∑ v ∈ O, c v) * sign (∑ v ∈ O, c v))) * s1 -
        (sign t * ψ (Function.update c u t)) * s2
  have s1 := sign_mul_self (edgeForm D.graph (indicator S))
  have s2 := sign_mul_self (∑ v ∈ O, (b + indicator S) v)
  have inner : measure α u 1 ψ (b + indicator S) =
      sign (edgeForm D.graph (indicator S)) * sign (∑ v ∈ O, (b + indicator S) v) *
        measure α u 0 ψ b := by
    simp only [measure, one_mul, zero_mul, sign_zero, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have k := key (b + indicator S) t
    rw [back] at k
    linear_combination (invSqrtTwo * phaseFactor α t) * k
  change sign (edgeForm D.graph (indicator S)) *
    (sign (∑ v ∈ O, (b + indicator S) v) * measure α u 1 ψ (b + indicator S)) = _
  rw [inner]
  linear_combination (measure α u 0 ψ b * (sign (∑ v ∈ O, (b + indicator S) v) *
    sign (∑ v ∈ O, (b + indicator S) v))) * s1 + measure α u 0 ψ b * s2

/-- With gflow, the corrected run does not depend on the outcomes. -/
theorem run_eq_project_zero (D : Diagram V m n) {layer : V → ℕ} {g : V → Finset V}
    (hg : D.IsGFlow layer g) (s : V → Bit) (l : List V) (ψ : State V) (nodup : l.Nodup)
    (measured : ∀ v ∈ l, layer v ≠ 0) (sorted : l.Pairwise fun u v => layer v ≤ layer u)
    (stable : ∀ v ∈ l, Stabilized D.graph (g v) ψ) :
    D.run g s l ψ = D.project (fun _ => 0) l ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons u l ih =>
    have hu := measured u (by simp)
    have self : u ∉ g u := fun h => lt_irrefl _ (hg.earlier u hu u h)
    have step : (if s u = 0 then measure (D.phase u) u 0 ψ
        else correct D g u (measure (D.phase u) u (s u) ψ)) = measure (D.phase u) u 0 ψ := by
      rcases bit_cases (s u) with h | h
      · simp [h]
      · rw [h, ite_eq_right one_ne_zero]
        exact correct_measure D g _ (stable u (by simp)) self ((hg.focused u hu u hu).2 rfl)
    rw [run, project, step]
    rw [List.nodup_cons] at nodup
    rw [List.pairwise_cons] at sorted
    refine ih _ nodup.2 (fun v hv => measured v (by simp [hv])) sorted.2 fun v hv => ?_
    have hv0 := measured v (by simp [hv])
    refine (stable v (by simp [hv])).measure _ _ (fun h => ?_) (fun h => ?_)
    · exact absurd (hg.earlier v hv0 u h) (not_lt_of_ge (sorted.1 v hv))
    · exact nodup.1 (((hg.focused v hv0 u hu).1 h) ▸ hv)

/-! ### Relation to the source tensor -/

/-- A run of projections sums the measured wires against their bras. -/
theorem project_eq_sum (D : Diagram V m n) (s : V → Bit) (l : List V) (nodup : l.Nodup)
    (ψ : State V) (b : V → Bit) :
    D.project s l ψ b = invSqrtTwo ^ l.length * ∑ f : V → Bit,
      (if ∀ v, v ∉ l → f v = b v then 1 else 0) *
        (l.map fun v => phaseFactor (D.phase v) (f v) * sign (s v * f v)).prod * ψ f := by
  have append (l₁ : List V) (u : V) (ψ : State V) :
      D.project s (l₁ ++ [u]) ψ = measure (D.phase u) u (s u) (D.project s l₁ ψ) := by
    induction l₁ generalizing ψ with
    | nil => rfl
    | cons w l₁ ih => exact ih _
  induction l using List.reverseRecOn generalizing b with
  | nil =>
    have e (f : V → Bit) : (∀ v, f v = b v) ↔ f = b := funext_iff.symm
    simp [project, e]
  | append_singleton l u ih =>
    rw [List.nodup_append_comm] at nodup
    have nd : u ∉ l ∧ l.Nodup := by simpa using nodup
    rw [append, measure]
    simp_rw [ih nd.2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_eq_single (f u)]
    · have e : (∀ v, v ∉ l → f v = Function.update b u (f u) v) ↔
          ∀ v, v ∉ l ++ [u] → f v = b v := by
        refine forall_congr' fun v => ?_
        by_cases h : v = u
        · subst h
          simp
        · simp [h]
      simp only [e, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_singleton, List.length_append, List.length_singleton, pow_succ]
      ring
    · intro t _ ht
      have : ¬∀ v, v ∉ l → f v = Function.update b u t v := fun h => ht (by
        have := h u nd.1
        rw [Function.update_self] at this
        exact this.symm)
      simp [this]
    · simp

/-- Projecting onto outcomes `s` without corrections gives the source with phase `s v` added
at each measured vertex. -/
theorem project_tensor (D : Diagram V m n) (hin : Function.Injective D.input)
    (hout : Function.Injective D.output) (s : V → Bit) (l : List V) (nodup : l.Nodup)
    (complete : ∀ v, v ∈ l ↔ ∀ i, D.output i ≠ v) (x : Fin m → Bit) (y : Fin n → Bit) :
    D.finish (D.project s l (D.resource y)) x =
      ({ D with phase := fun v => D.phase v + if v ∈ l then ((s v).val : ℝ) else 0 } :
        Diagram V m n).tensor x y := by
  have shift (v : V) (t : Bit) :
      phaseFactor (D.phase v + ((s v).val : ℝ)) t = phaseFactor (D.phase v) t * sign (s v * t) := by
    have e := phaseFactor_intCast ((s v).val : ℤ) t
    rw [← phaseFactor_mul]
    congr 1
    simpa using e
  have cardIn : ((univ.filter fun v => ∀ i, D.input i ≠ v).card : ℤ) = Fintype.card V - n := by
    have e : (univ.filter fun v => ∀ i, D.input i ≠ v) = (univ.image D.input)ᶜ := by
      ext v
      simp
    have c : (univ.image D.input).card = n := by
      rw [Finset.card_image_of_injective _ hin, Finset.card_fin]
    have le := Finset.card_le_univ (univ.image D.input)
    rw [e, Finset.card_compl, Nat.cast_sub le, c]
  have listSet : l.toFinset = (univ.image D.output)ᶜ := by
    ext v
    simp [complete]
  have cardOut : (l.length : ℤ) = Fintype.card V - m := by
    have c : (univ.image D.output).card = m := by
      rw [Finset.card_image_of_injective _ hout, Finset.card_fin]
    have le := Finset.card_le_univ (univ.image D.output)
    rw [← List.toFinset_card_of_nodup nodup, listSet, Finset.card_compl, Nat.cast_sub le, c]
  rw [tensor_eq_sum_term, finish, project_eq_sum D s l nodup]
  simp_rw [term_eq_signTerm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have cond : (∀ v, v ∉ l → f v = Function.extend D.output x 0 v) ↔
      ∀ i, x i = f (D.output i) := by
    constructor
    · intro h i
      have := h (D.output i) (fun hl => (complete _).1 hl i rfl)
      rw [hout.extend_apply] at this
      exact this.symm
    · intro h v hv
      rw [complete] at hv
      push Not at hv
      obtain ⟨i, rfl⟩ := hv
      rw [hout.extend_apply, h i]
  by_cases hx : ∀ i, x i = f (D.output i)
  · have phases : (∏ v, phaseFactor (D.phase v + if v ∈ l then ((s v).val : ℝ) else 0) (f v)) =
        (l.map fun v => phaseFactor (D.phase v) (f v) * sign (s v * f v)).prod *
          ∏ i, phaseFactor (D.phase (D.output i)) (x i) := by
      rw [← List.prod_toFinset _ nodup, listSet,
        ← Finset.prod_compl_mul_prod (univ.image D.output),
        Finset.prod_image fun a _ b _ h => hout h]
      congr 1
      · refine Finset.prod_congr rfl fun v hv => ?_
        rw [← listSet, List.mem_toFinset] at hv
        rw [ite_eq_left hv, shift]
      · refine Finset.prod_congr rfl fun i _ => ?_
        have : D.output i ∉ l := fun hl => (complete _).1 hl i rfl
        rw [ite_eq_right this, add_zero, hx i]
    have outs : (∏ i, if x i = f (D.output i) then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun i _ => ite_eq_left (hx i)
    have power : (Real.sqrt 2 : ℂ) ^
          (2 * (Fintype.card V : ℤ) - n - m - (edgeCount D.graph : ℤ)) *
        invSqrtTwo ^ l.length * invSqrtTwo ^ (univ.filter fun v => ∀ i, D.input i ≠ v).card =
        (Real.sqrt 2 : ℂ) ^ (-(edgeCount D.graph : ℤ)) := by
      have p (k : ℕ) : invSqrtTwo ^ k = (Real.sqrt 2 : ℂ) ^ (-(k : ℤ)) := by
        rw [invSqrtTwo, inv_pow, zpow_neg, zpow_natCast]
      rw [p, p, ← zpow_add₀ sqrt_two_ne_zero, ← zpow_add₀ sqrt_two_ne_zero, cardIn, cardOut]
      congr 1
      ring
    simp only [signTerm, resource, ite_eq_left (cond.2 hx), phases, outs, ← power]
    ring
  · have zero : (∏ i, if x i = f (D.output i) then (1 : ℂ) else 0) = 0 := by
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)
    simp [signTerm, ite_eq_right (mt cond.1 hx), zero]

/-- **Gflow soundness.** For every outcome assignment the corrected measurement run is the
source tensor exactly, with its scalar and phase, on every ordered input and output. -/
theorem gflow_sound (D : Diagram V m n) (hin : Function.Injective D.input)
    (hout : Function.Injective D.output) {layer : V → ℕ} {g : V → Finset V}
    (hg : D.IsGFlow layer g) {l : List V} (hl : IsOrder layer l) (s : V → Bit)
    (x : Fin m → Bit) (y : Fin n → Bit) :
    D.finish (D.run g s l (D.resource y)) x = D.tensor x y := by
  rw [run_eq_project_zero D hg s l _ hl.nodup (fun v hv => (hl.complete v).1 hv) hl.sorted
    fun v hv => resource_stabilized D y _ (hg.noninput v ((hl.complete v).1 hv))]
  rw [project_tensor D hin hout _ l hl.nodup fun v => by
    rw [hl.complete, Ne, hg.output_layer]
    push Not
    rfl]
  simp

/-- Corrections act only on wires that are not yet measured: the X part is in earlier-numbered
layers, and the Z part is on outputs. -/
theorem correction_support (D : Diagram V m n) {layer : V → ℕ} {g : V → Finset V}
    (hg : D.IsGFlow layer g) {u : V} (hu : layer u ≠ 0) :
    (∀ v ∈ g u, layer v < layer u) ∧
      ∀ v ∈ (oddNeighborhood D.graph (g u)).erase u, ∃ i, D.output i = v := by
  refine ⟨hg.earlier u hu, fun v hv => ?_⟩
  rw [Finset.mem_erase] at hv
  by_contra h
  exact hv.1 ((hg.focused u hu v (mt (hg.output_layer v).1 h)).1 hv.2)

omit [LinearOrder V] in
/-- Every layer function admits a valid measurement order. -/
theorem exists_order (layer : V → ℕ) : ∃ l, IsOrder layer l := by
  let r : V → V → Prop := fun u v => layer v ≤ layer u
  have : DecidableRel r := fun _ _ => Nat.decLe _ _
  have : Std.Total r := ⟨fun a b => Nat.le_total _ _⟩
  have : IsTrans V r := ⟨fun _ _ _ h1 h2 => Nat.le_trans h2 h1⟩
  let S : Finset V := univ.filter fun v => layer v ≠ 0
  have p := List.perm_insertionSort r S.toList
  exact ⟨S.toList.insertionSort r, p.nodup_iff.2 S.nodup_toList,
    fun v => by rw [p.mem_iff]; simp [S], List.pairwise_insertionSort r _⟩

/-- The hypotheses are satisfiable: one measured input joined to one output. -/
theorem gflow_exists (α : ℝ) :
    ∃ (D : Diagram (Fin 2) 1 1) (layer : Fin 2 → ℕ) (g : Fin 2 → Finset (Fin 2)),
      D.IsGFlow layer g ∧ Function.Injective D.input ∧ Function.Injective D.output ∧
        D.phase 0 = α := by
  let D : Diagram (Fin 2) 1 1 :=
    { graph := ⊤, phase := fun _ => α, output := fun _ => 1, input := fun _ => 0, scalar := 1 }
  refine ⟨D, ![1, 0], fun _ => {1}, ⟨?_, ?_, ?_, ?_⟩, Function.injective_of_subsingleton _,
    Function.injective_of_subsingleton _, rfl⟩
  · intro v
    fin_cases v <;> simp [D]
  · intro u _ v hv i
    simp only [Finset.mem_singleton] at hv
    simp [D, hv]
  · intro u hu v hv
    fin_cases u <;> simp_all
  · intro u hu w hw
    fin_cases u <;> fin_cases w <;> simp_all [oddNeighborhood, D, Finset.filter_singleton]

end Diagram
end GeoZX.ZX
