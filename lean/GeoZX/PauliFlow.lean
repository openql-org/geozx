/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-/
import GeoZX.GFlow

/-!
Soundness of Pauli flow for the XY, X and Y labels inferred from spider phases, from
docs/specifications/pauli-flow.md and docs/specifications/measurement-pattern.md.

Corrections use the contract's data: canonical Paulis on unmeasured wires, the sign `ζ` of
the restricted stabilizer, and the local factor `η` of the measured wire. Correction sets may
contain the measured vertex itself and vertices that are already measured.
-/

open Finset

namespace GeoZX.ZX.Diagram

attribute [local instance 2000] LinearOrder.toDecidableEq
attribute [local instance] adjDecidable

variable {V : Type*} [Fintype V] [LinearOrder V] {m n : ℕ}

/-! ### Labels and flow conditions -/

/-- Phase `0` or `π`: an X measurement. -/
def IsXPhase (α : ℝ) : Prop := ∃ k : ℤ, α = k

/-- Phase `±π/2`: a Y measurement. -/
def IsYPhase (α : ℝ) : Prop := ∃ k : ℤ, α = 1 / 2 + k

/-- Requirement at the corrected vertex, given membership `x` in the correction set and `z`
in its odd neighborhood. -/
def LocalCondition (α : ℝ) (x z : Prop) : Prop :=
  (IsXPhase α ∧ z) ∨ (IsYPhase α ∧ (x ∧ ¬z ∨ ¬x ∧ z)) ∨ (¬x ∧ z)

/-- Requirement at another vertex that is not later: the induced Pauli commutes with its
measurement. -/
def CommutingCondition (α : ℝ) (x z : Prop) : Prop :=
  (IsXPhase α ∧ ¬z) ∨ (IsYPhase α ∧ (x ↔ z)) ∨ (¬x ∧ ¬z)

/-- Pauli flow with labels X, Y and XY inferred from the phases. -/
structure IsPauliFlow (D : Diagram V m n) (layer : V → ℕ) (g : V → Finset V) : Prop where
  output_layer : ∀ v, layer v = 0 ↔ ∃ i, D.output i = v
  noninput : ∀ u, layer u ≠ 0 → ∀ v ∈ g u, ∀ i, D.input i ≠ v
  target : ∀ u, layer u ≠ 0 →
    LocalCondition (D.phase u) (u ∈ g u) (u ∈ oddNeighborhood D.graph (g u))
  others : ∀ u, layer u ≠ 0 → ∀ w, w ≠ u → layer u ≤ layer w →
    CommutingCondition (D.phase w) (w ∈ g u) (w ∈ oddNeighborhood D.graph (g u))

omit [LinearOrder V] in
/-- A focused XY gflow is a Pauli flow, whatever the phases are. -/
theorem IsGFlow.isPauliFlow {D : Diagram V m n} {layer : V → ℕ} {g : V → Finset V}
    (h : D.IsGFlow layer g) : D.IsPauliFlow layer g where
  output_layer := h.output_layer
  noninput := h.noninput
  target u hu := Or.inr (Or.inr ⟨fun hs => lt_irrefl _ (h.earlier u hu u hs),
    (h.focused u hu u hu).2 rfl⟩)
  others u hu w hw hl := Or.inr (Or.inr ⟨fun hs => absurd (h.earlier u hu w hs) (not_lt_of_ge hl),
    fun ho => hw ((h.focused u hu w (by omega)).1 ho)⟩)

/-- `exp(iπα)`. -/
noncomputable def root (α : ℝ) : ℂ := phaseFactor α 1

theorem root_sq_of_x {α : ℝ} (h : IsXPhase α) : root α * root α = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [root, phaseFactor_intCast, sign_mul_self]

theorem root_sq_of_y {α : ℝ} (h : IsYPhase α) : root α * root α = -1 := by
  obtain ⟨k, h⟩ := h
  exact half_phase_sq α k h

/-! ### Specified corrections -/

/-- Sign `ζ` of the stabilizer product restricted through measured wires `P`: its canonical
sign times the eigenvalue of each canonical past Pauli, `exp(iπα)` for X and `i exp(iπα)`
for Y. -/
noncomputable def pastSign (D : Diagram V m n) (S P : Finset V) : ℂ :=
  sign (edgeForm D.graph (indicator S)) *
    (-Complex.I) ^ (S ∩ oddNeighborhood D.graph S).card *
    ∏ w ∈ P, if w ∈ S then
      (if w ∈ oddNeighborhood D.graph S then Complex.I * root (D.phase w) else root (D.phase w))
      else 1

/-- Local factor `η`: one for Z, `-exp(iπα)` for X and `-i exp(iπα)` for Y. -/
noncomputable def localFactor (D : Diagram V m n) (S : Finset V) (u : V) : ℂ :=
  if u ∈ S then
    (if u ∈ oddNeighborhood D.graph S then -Complex.I * root (D.phase u) else -root (D.phase u))
  else 1

/-- Canonical Pauli product: X on `S \ O`, Z on `O \ S` and `Y = iXZ` on `S ∩ O`. -/
noncomputable def canonicalPauli (S O : Finset V) (ψ : State V) : State V := fun b =>
  Complex.I ^ (S ∩ O).card * pauliX S (pauliZ O ψ) b

/-- Correction after outcome one at `u` with `P` already measured: canonical Paulis on the
unmeasured wires and the global factor `(ζη)⁻¹`. -/
noncomputable def pauliCorrect (D : Diagram V m n) (g : V → Finset V) (P : Finset V) (u : V)
    (ψ : State V) : State V := fun b =>
  (pastSign D (g u) P * localFactor D (g u) u)⁻¹ *
    canonicalPauli (g u \ insert u P) (oddNeighborhood D.graph (g u) \ insert u P) ψ b

/-- Measure in list order; `P` collects the wires already measured. -/
noncomputable def pauliRun (D : Diagram V m n) (g : V → Finset V) (s : V → Bit) :
    Finset V → List V → State V → State V
  | _, [], ψ => ψ
  | P, u :: l, ψ =>
    pauliRun D g s (insert u P) l (if s u = 0 then measure (D.phase u) u 0 ψ
      else pauliCorrect D g P u (measure (D.phase u) u (s u) ψ))

/-! ### Stabilizers restricted to unmeasured wires -/

/-- Flipping `S` multiplies the amplitude by `κ` and the signs on `O`. -/
def Covariant (S O : Finset V) (κ : ℂ) (ψ : State V) : Prop :=
  ∀ b, ψ (b + indicator S) = κ * sign (∑ v ∈ O, b v) * ψ b

omit [Fintype V] in
/-- The relation for the two values of one wire, with that wire removed from both sets. -/
theorem Covariant.at_wire {S O : Finset V} {κ : ℂ} {ψ : State V} (h : Covariant S O κ ψ)
    (u : V) (b : V → Bit) (t : Bit) :
    ψ (Function.update (b + indicator (S.erase u)) u (t + indicator S u)) =
      κ * sign (indicator O u * t) * sign (∑ v ∈ O.erase u, b v) *
        ψ (Function.update b u t) := by
  have e : Function.update (b + indicator (S.erase u)) u (t + indicator S u) =
      Function.update b u t + indicator S := by
    funext v
    by_cases hv : v = u
    · subst hv
      simp
    · simp [hv, indicator]
  have o : ∑ v ∈ O, Function.update b u t v = indicator O u * t + ∑ v ∈ O.erase u, b v := by
    by_cases hu : u ∈ O
    · rw [← Finset.add_sum_erase _ _ hu, Function.update_self,
        sum_update_of_notMem _ _ (Finset.notMem_erase u O)]
      simp [indicator, hu]
    · rw [sum_update_of_notMem _ _ hu, Finset.erase_eq_of_notMem hu]
      simp [indicator, hu]
  rw [e, h, o, sign_add_eq]
  ring

omit [Fintype V] in
theorem measure_eq (α : ℝ) (u : V) (s : Bit) (ψ : State V) (b : V → Bit) :
    measure α u s ψ b = invSqrtTwo *
      (ψ (Function.update b u 0) + root α * sign s * ψ (Function.update b u 1)) := by
  simp [measure, sum_bit, phaseFactor_zero_bit, root, sign_zero]
where
  phaseFactor_zero_bit (α : ℝ) : phaseFactor α 0 = 1 := by simp [phaseFactor]

omit [Fintype V] in
/-- Measuring a commuting wire removes it from the relation and records its eigenvalue. -/
theorem Covariant.measure {S O : Finset V} {κ : ℂ} {ψ : State V} (h : Covariant S O κ ψ)
    {α : ℝ} {u : V} (c : CommutingCondition α (u ∈ S) (u ∈ O)) :
    Covariant (S.erase u) (O.erase u) (κ * if u ∈ S then root α else 1)
      (Diagram.measure α u 0 ψ) := by
  intro b
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  have h0 := h.at_wire u b 0
  have h1 := h.at_wire u b 1
  simp only [measure_eq, sign_zero, mul_one]
  have none (hs : u ∉ S) (ho : u ∉ O) : invSqrtTwo *
      (ψ (Function.update (b + indicator (S.erase u)) u 0) +
        root α * ψ (Function.update (b + indicator (S.erase u)) u 1)) =
      (κ * if u ∈ S then root α else 1) * sign (∑ v ∈ O.erase u, b v) *
        (invSqrtTwo * (ψ (Function.update b u 0) + root α * ψ (Function.update b u 1))) := by
    simp only [indicator, hs, ho, ite_false, add_zero, zero_mul, sign_zero, mul_one] at h0 h1 ⊢
    linear_combination invSqrtTwo * h0 + invSqrtTwo * root α * h1
  by_cases hs : u ∈ S
  · by_cases ho : u ∈ O
    · have hy : IsYPhase α := by
        rcases c with c | c | c
        · exact absurd ho c.2
        · exact c.1
        · exact absurd hs c.1
      have q := root_sq_of_y hy
      simp only [indicator, hs, ho, ite_true, zero_add, h11, one_mul, sign_zero, sign_one,
        mul_one] at h0 h1 ⊢
      linear_combination invSqrtTwo * h1 + invSqrtTwo * root α * h0 -
        (invSqrtTwo * κ * sign (∑ v ∈ O.erase u, b v) * ψ (Function.update b u 1)) * q
    · have hx : IsXPhase α := by
        rcases c with c | c | c
        · exact c.1
        · exact absurd (c.2.1 hs) ho
        · exact absurd hs c.1
      have q := root_sq_of_x hx
      simp only [indicator, hs, ho, ite_true, ite_false, zero_add, h11, zero_mul, sign_zero,
        mul_one] at h0 h1 ⊢
      linear_combination invSqrtTwo * h1 + invSqrtTwo * root α * h0 -
        (invSqrtTwo * κ * sign (∑ v ∈ O.erase u, b v) * ψ (Function.update b u 1)) * q
  · refine none hs fun ho => ?_
    rcases c with c | c | c
    · exact c.2 ho
    · exact hs (c.2.2 ho)
    · exact c.2 ho

omit [Fintype V] in
/-- Outcome zero on the shifted state is outcome one, up to the recorded factor. -/
theorem Covariant.outcomes {S O : Finset V} {κ : ℂ} {ψ : State V} (h : Covariant S O κ ψ)
    {α : ℝ} {u : V} (c : LocalCondition α (u ∈ S) (u ∈ O)) (b : V → Bit) :
    Diagram.measure α u 0 ψ (b + indicator (S.erase u)) =
      (κ * if u ∈ S then root α else 1) * sign (∑ v ∈ O.erase u, b v) *
        Diagram.measure α u 1 ψ b := by
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  have h0 := h.at_wire u b 0
  have h1 := h.at_wire u b 1
  simp only [measure_eq, sign_zero, sign_one, mul_one]
  by_cases hs : u ∈ S
  · by_cases ho : u ∈ O
    · have hx : IsXPhase α := by
        rcases c with c | ⟨_, c | c⟩ | c
        · exact c.1
        · exact absurd ho c.2
        · exact absurd hs c.1
        · exact absurd hs c.1
      have q := root_sq_of_x hx
      simp only [indicator, hs, ho, ite_true, zero_add, h11, one_mul, sign_zero, sign_one,
        mul_one] at h0 h1 ⊢
      linear_combination invSqrtTwo * h1 + invSqrtTwo * root α * h0 +
        (invSqrtTwo * κ * sign (∑ v ∈ O.erase u, b v) * ψ (Function.update b u 1)) * q
    · have hy : IsYPhase α := by
        rcases c with c | c | c
        · exact absurd c.2 ho
        · exact c.1
        · exact absurd c.2 ho
      have q := root_sq_of_y hy
      simp only [indicator, hs, ho, ite_true, ite_false, zero_add, h11, zero_mul, sign_zero,
        mul_one] at h0 h1 ⊢
      linear_combination invSqrtTwo * h1 + invSqrtTwo * root α * h0 +
        (invSqrtTwo * κ * sign (∑ v ∈ O.erase u, b v) * ψ (Function.update b u 1)) * q
  · have ho : u ∈ O := by
      rcases c with c | ⟨_, c | c⟩ | c
      · exact c.2
      · exact absurd c.1 hs
      · exact c.2
      · exact c.2
    simp only [indicator, hs, ho, ite_true, ite_false, add_zero, one_mul, sign_zero, sign_one,
      mul_one] at h0 h1 ⊢
    linear_combination invSqrtTwo * h0 + invSqrtTwo * root α * h1

/-! ### The specified factor -/

/-- Edge sign times `exp(iπα)` for each measured wire in the correction set. -/
noncomputable def recordedFactor (D : Diagram V m n) (S P : Finset V) : ℂ :=
  sign (edgeForm D.graph (indicator S)) * ∏ w ∈ P, if w ∈ S then root (D.phase w) else 1

/-- A stabilizer product has an even number of canonical Y factors. -/
theorem even_y_count (G : SimpleGraph V) (S : Finset V) :
    Even (S ∩ oddNeighborhood G S).card := by
  have two (r : Bit) : r + r = 0 := by revert r; decide
  have h := edgeForm_add G S (indicator S)
  have z : indicator S + indicator S = 0 := funext fun v => two _
  have z' : edgeForm G (0 : V → Bit) = 0 := by simp [edgeForm]
  rw [z, z', two, zero_add] at h
  have c : ∑ v ∈ oddNeighborhood G S, indicator S v =
      ((S ∩ oddNeighborhood G S).card : Bit) := by
    simp only [indicator, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.inter_comm]
  rw [c, natCast_bit] at h
  by_contra hn
  rw [ite_eq_left (Nat.not_even_iff_odd.1 hn)] at h
  exact zero_ne_one h

/-- `(ζη)⁻¹` together with the phases of future Y factors is the recorded factor. -/
theorem specified_factor (D : Diagram V m n) (S P : Finset V) {u : V} (hu : u ∉ P)
    (target : LocalCondition (D.phase u) (u ∈ S) (u ∈ oddNeighborhood D.graph S))
    (past : ∀ w ∈ P, CommutingCondition (D.phase w) (w ∈ S) (w ∈ oddNeighborhood D.graph S)) :
    (pastSign D S P * localFactor D S u)⁻¹ *
        Complex.I ^ ((S \ insert u P) ∩ (oddNeighborhood D.graph S \ insert u P)).card =
      recordedFactor D S (insert u P) := by
  set O := oddNeighborhood D.graph S
  have hI := Complex.I_mul_I
  let y : V → ℂ := fun w => if w ∈ S ∧ w ∈ O then Complex.I else 1
  let r : V → ℂ := fun w => if w ∈ S then root (D.phase w) else 1
  -- Inverse of each eigenvalue and of the local factor.
  have hp : (∏ w ∈ P, if w ∈ S then
      (if w ∈ O then Complex.I * root (D.phase w) else root (D.phase w)) else 1) *
        ∏ w ∈ P, (y w * r w) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun w hw => ?_
    have c := past w hw
    by_cases hs : w ∈ S
    · by_cases ho : w ∈ O
      · have q := root_sq_of_y (α := D.phase w) (by
          rcases c with c | c | c
          · exact absurd ho c.2
          · exact c.1
          · exact absurd hs c.1)
        simp only [y, r, hs, ho, and_self, ite_true]
        linear_combination (root (D.phase w) * root (D.phase w)) * hI - q
      · have q := root_sq_of_x (α := D.phase w) (by
          rcases c with c | c | c
          · exact c.1
          · exact absurd (c.2.1 hs) ho
          · exact absurd hs c.1)
        simpa [y, r, hs, ho] using q
    · simp [y, r, hs]
  have hl : localFactor D S u * (y u * r u) = 1 := by
    by_cases hs : u ∈ S
    · by_cases ho : u ∈ O
      · have q := root_sq_of_x (α := D.phase u) (by
          rcases target with c | ⟨_, c | c⟩ | c
          · exact c.1
          · exact absurd ho c.2
          · exact absurd hs c.1
          · exact absurd hs c.1)
        have ho' : u ∈ oddNeighborhood D.graph S := ho
        simp only [localFactor, y, r, hs, ho, ho', and_self, ite_true]
        linear_combination (-(root (D.phase u) * root (D.phase u))) * hI + q
      · have q := root_sq_of_y (α := D.phase u) (by
          rcases target with c | c | c
          · exact absurd c.2 ho
          · exact c.1
          · exact absurd c.2 ho)
        have ho' : u ∉ oddNeighborhood D.graph S := ho
        simp only [localFactor, y, r, hs, ho, ho', and_false, ite_true, ite_false, one_mul]
        linear_combination -q
    · simp [localFactor, y, r, hs]
  -- All Y factors, split at the measured wires.
  have count : Complex.I ^ (S ∩ O).card =
      Complex.I ^ ((S \ insert u P) ∩ (O \ insert u P)).card * ∏ w ∈ insert u P, y w := by
    have c1 : Complex.I ^ (S ∩ O).card = ∏ w, y w := by
      rw [← Finset.prod_const, ← Finset.prod_filter]
      exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
    have c2 : Complex.I ^ ((S \ insert u P) ∩ (O \ insert u P)).card =
        ∏ w ∈ (insert u P)ᶜ, y w := by
      rw [← Finset.prod_const, ← Finset.prod_filter]
      exact Finset.prod_congr (by ext; simp; tauto) fun _ _ => rfl
    rw [c1, c2, Finset.prod_compl_mul_prod]
  have even : Complex.I ^ (S ∩ O).card * Complex.I ^ (S ∩ O).card = 1 := by
    rw [← mul_pow, hI]
    exact (even_y_count D.graph S).neg_one_pow
  have cancel : (-Complex.I) ^ (S ∩ O).card * Complex.I ^ (S ∩ O).card = 1 := by
    rw [← mul_pow, neg_mul, hI, neg_neg, one_pow]
  have s1 := sign_mul_self (edgeForm D.graph (indicator S))
  have inverse : (pastSign D S P * localFactor D S u)⁻¹ =
      sign (edgeForm D.graph (indicator S)) * Complex.I ^ (S ∩ O).card *
        ∏ w ∈ insert u P, (y w * r w) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [Finset.prod_insert hu, pastSign]
    calc _ = (sign (edgeForm D.graph (indicator S)) * sign (edgeForm D.graph (indicator S))) *
          ((-Complex.I) ^ (S ∩ O).card * Complex.I ^ (S ∩ O).card) *
          ((∏ w ∈ P, if w ∈ S then
            (if w ∈ O then Complex.I * root (D.phase w) else root (D.phase w)) else 1) *
            ∏ w ∈ P, (y w * r w)) * (localFactor D S u * (y u * r u)) := by ring
      _ = 1 := by rw [s1, cancel, hp, hl]; norm_num
  rw [inverse, Finset.prod_mul_distrib, recordedFactor]
  calc _ = sign (edgeForm D.graph (indicator S)) * (∏ w ∈ insert u P, r w) *
        (Complex.I ^ (S ∩ O).card *
          (Complex.I ^ ((S \ insert u P) ∩ (O \ insert u P)).card * ∏ w ∈ insert u P, y w)) := by
        ring
    _ = _ := by rw [← count, even, mul_one]

/-- `ζ` is a sign, as the implementation's Boolean representation requires. -/
theorem pastSign_sq (D : Diagram V m n) (S P : Finset V)
    (past : ∀ w ∈ P, CommutingCondition (D.phase w) (w ∈ S) (w ∈ oddNeighborhood D.graph S)) :
    pastSign D S P * pastSign D S P = 1 := by
  have hI := Complex.I_mul_I
  have p : ∀ w ∈ P, ((if w ∈ S then (if w ∈ oddNeighborhood D.graph S then
      Complex.I * root (D.phase w) else root (D.phase w)) else 1) *
      if w ∈ S then (if w ∈ oddNeighborhood D.graph S then
      Complex.I * root (D.phase w) else root (D.phase w)) else 1) = 1 := by
    intro w hw
    have c := past w hw
    by_cases hs : w ∈ S
    · by_cases ho : w ∈ oddNeighborhood D.graph S
      · have q := root_sq_of_y (α := D.phase w) (by
          rcases c with c | c | c
          · exact absurd ho c.2
          · exact c.1
          · exact absurd hs c.1)
        simp only [hs, ho, ite_true]
        linear_combination (root (D.phase w) * root (D.phase w)) * hI - q
      · have q := root_sq_of_x (α := D.phase w) (by
          rcases c with c | c | c
          · exact c.1
          · exact absurd (c.2.1 hs) ho
          · exact absurd hs c.1)
        simpa [hs, ho] using q
    · simp [hs]
  have e : (-Complex.I) ^ (S ∩ oddNeighborhood D.graph S).card *
      (-Complex.I) ^ (S ∩ oddNeighborhood D.graph S).card = 1 := by
    rw [← mul_pow, neg_mul_neg, hI]
    exact (even_y_count D.graph S).neg_one_pow
  have s1 := sign_mul_self (edgeForm D.graph (indicator S))
  have p' := Finset.prod_eq_one p
  rw [Finset.prod_mul_distrib] at p'
  rw [pastSign, mul_mul_mul_comm, mul_mul_mul_comm (sign _), s1, e, p']
  norm_num

/-- `η` as phase angles: `α + 1` for a local X and `α + 3/2` for a local Y. -/
theorem local_angles (α : ℝ) :
    phaseFactor (α + 1) 1 = -root α ∧ phaseFactor (α + 3 / 2) 1 = -Complex.I * root α := by
  have one : phaseFactor 1 1 = -1 := by
    have := phaseFactor_intCast 1 1
    simpa [sign] using this
  have half : phaseFactor (1 / 2) 1 = Complex.I := by
    rw [phaseFactor, ite_eq_right one_ne_zero]
    refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
    congr 1
    push_cast
    ring
  constructor
  · rw [← phaseFactor_mul, one, root]
    ring
  · rw [show α + 3 / 2 = α + 1 + 1 / 2 by ring, ← phaseFactor_mul, ← phaseFactor_mul, one, half,
      root]
    ring

/-! ### Soundness -/

/-- One corrected outcome equals outcome zero exactly. -/
theorem pauliCorrect_measure (D : Diagram V m n) (g : V → Finset V) (P : Finset V) {u : V}
    {ψ : State V} (hu : u ∉ P)
    (target : LocalCondition (D.phase u) (u ∈ g u) (u ∈ oddNeighborhood D.graph (g u)))
    (past : ∀ w ∈ P,
      CommutingCondition (D.phase w) (w ∈ g u) (w ∈ oddNeighborhood D.graph (g u)))
    (h : Covariant (g u \ P) (oddNeighborhood D.graph (g u) \ P) (recordedFactor D (g u) P) ψ) :
    pauliCorrect D g P u (measure (D.phase u) u 1 ψ) = measure (D.phase u) u 0 ψ := by
  funext b
  have two : ∀ x y : Bit, x + y + y = x := by decide
  have eS : (g u \ P).erase u = g u \ insert u P := by ext; simp; tauto
  have eO : (oddNeighborhood D.graph (g u) \ P).erase u =
      oddNeighborhood D.graph (g u) \ insert u P := by ext; simp; tauto
  have mS : u ∈ g u \ P ↔ u ∈ g u := by simp [hu]
  have mO : u ∈ oddNeighborhood D.graph (g u) \ P ↔ u ∈ oddNeighborhood D.graph (g u) := by
    simp [hu]
  have k := h.outcomes (α := D.phase u) (u := u) (by rw [mS, mO]; exact target)
    (b + indicator (g u \ insert u P))
  have back : b + indicator (g u \ insert u P) + indicator (g u \ insert u P) = b :=
    funext fun v => two _ _
  rw [eS, eO, back] at k
  simp only [mS] at k
  have f : recordedFactor D (g u) (insert u P) =
      recordedFactor D (g u) P * if u ∈ g u then root (D.phase u) else 1 := by
    rw [recordedFactor, recordedFactor, Finset.prod_insert hu]
    ring
  rw [k, ← f, ← specified_factor D (g u) P hu target past]
  simp only [pauliCorrect, canonicalPauli, pauliX, pauliZ]
  ring

/-- With Pauli flow, the corrected run does not depend on the outcomes. -/
theorem pauliRun_eq_project_zero (D : Diagram V m n) {layer : V → ℕ} {g : V → Finset V}
    (hg : D.IsPauliFlow layer g) (s : V → Bit) (l : List V) (P : Finset V) (ψ : State V)
    (nodup : l.Nodup) (fresh : ∀ v ∈ l, v ∉ P) (measured : ∀ v ∈ l, layer v ≠ 0)
    (sorted : l.Pairwise fun u v => layer v ≤ layer u)
    (past : ∀ w ∈ P, ∀ v ∈ l, layer v ≤ layer w)
    (stable : ∀ v ∈ l, Covariant (g v \ P) (oddNeighborhood D.graph (g v) \ P)
      (recordedFactor D (g v) P) ψ) :
    D.pauliRun g s P l ψ = D.project (fun _ => 0) l ψ := by
  induction l generalizing P ψ with
  | nil => rfl
  | cons u l ih =>
    have hu := measured u (by simp)
    have huP := fresh u (by simp)
    have step : (if s u = 0 then measure (D.phase u) u 0 ψ
        else pauliCorrect D g P u (measure (D.phase u) u (s u) ψ)) =
          measure (D.phase u) u 0 ψ := by
      rcases bit_cases (s u) with h | h
      · simp [h]
      · rw [h, ite_eq_right one_ne_zero]
        exact pauliCorrect_measure D g P huP (hg.target u hu)
          (fun w hw => hg.others u hu w (fun e => huP (e ▸ hw)) (past w hw u (by simp)))
          (stable u (by simp))
    rw [pauliRun, project, step]
    rw [List.nodup_cons] at nodup
    rw [List.pairwise_cons] at sorted
    refine ih (insert u P) _ nodup.2 (fun v hv => ?_) (fun v hv => measured v (by simp [hv]))
      sorted.2 (fun w hw v hv => ?_) fun v hv => ?_
    · rw [Finset.mem_insert, not_or]
      exact ⟨fun e => nodup.1 (e ▸ hv), fresh v (by simp [hv])⟩
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact sorted.1 v hv
      · exact past w hw v (by simp [hv])
    · have hne : u ≠ v := fun e => nodup.1 (e ▸ hv)
      have eS : (g v \ P).erase u = g v \ insert u P := by ext; simp; tauto
      have eO : (oddNeighborhood D.graph (g v) \ P).erase u =
          oddNeighborhood D.graph (g v) \ insert u P := by ext; simp; tauto
      have mS : u ∈ g v \ P ↔ u ∈ g v := by simp [huP]
      have mO : u ∈ oddNeighborhood D.graph (g v) \ P ↔ u ∈ oddNeighborhood D.graph (g v) := by
        simp [huP]
      have c := (stable v (by simp [hv])).measure (α := D.phase u) (u := u) (by
        rw [mS, mO]
        exact hg.others v (measured v (by simp [hv])) u hne (sorted.1 v hv))
      have f : recordedFactor D (g v) (insert u P) =
          recordedFactor D (g v) P * if u ∈ g v \ P then root (D.phase u) else 1 := by
        simp only [mS]
        rw [recordedFactor, recordedFactor, Finset.prod_insert huP]
        ring
      rwa [eS, eO, ← f] at c

/-- **Pauli-flow soundness for XY, X and Y labels.** With the specified canonical Pauli
corrections and factors `(ζη)⁻¹`, every outcome assignment gives the source tensor exactly,
with its scalar and phase, on every ordered input and output. -/
theorem pauli_flow_sound (D : Diagram V m n) (hin : Function.Injective D.input)
    (hout : Function.Injective D.output) {layer : V → ℕ} {g : V → Finset V}
    (hg : D.IsPauliFlow layer g) {l : List V} (hl : IsOrder layer l) (s : V → Bit)
    (x : Fin m → Bit) (y : Fin n → Bit) :
    D.finish (D.pauliRun g s ∅ l (D.resource y)) x = D.tensor x y := by
  rw [pauliRun_eq_project_zero D hg s l ∅ _ hl.nodup (by simp)
    (fun v hv => (hl.complete v).1 hv) hl.sorted (by simp) fun v hv b => by
      have r := resource_stabilized D y _ (hg.noninput v ((hl.complete v).1 hv)) b
      simpa [recordedFactor] using r]
  rw [project_tensor D hin hout _ l hl.nodup fun v => by
    rw [hl.complete, Ne, hg.output_layer]
    push Not
    rfl]
  simp

/-- Pauli flow is strictly more general: one isolated Y-measured vertex has a Pauli flow but
no focused XY gflow. -/
theorem pauli_flow_strict :
    ∃ D : Diagram (Fin 1) 0 0, (∃ layer g, D.IsPauliFlow layer g) ∧
      ¬∃ layer g, D.IsGFlow layer g := by
  let D : Diagram (Fin 1) 0 0 :=
    { graph := ⊥, phase := fun _ => 1 / 2, output := Fin.elim0, input := Fin.elim0, scalar := 1 }
  refine ⟨D, ⟨fun _ => 1, fun u => {u}, ⟨?_, ?_, ?_, ?_⟩⟩, ?_⟩
  · intro v
    simp
  · intro u _ v _ i
    exact i.elim0
  · intro u _
    exact Or.inr (Or.inl ⟨⟨0, by simp [D]⟩, Or.inl ⟨by simp, by simp [oddNeighborhood, D]⟩⟩)
  · intro u _ w hw
    exact absurd (Subsingleton.elim w u) hw
  · rintro ⟨layer, g, h⟩
    have h0 : layer 0 ≠ 0 := fun e => by
      obtain ⟨i, _⟩ := (h.output_layer 0).1 e
      exact i.elim0
    have := (h.focused 0 h0 0 h0).2 rfl
    simp [oddNeighborhood, D] at this

end GeoZX.ZX.Diagram
