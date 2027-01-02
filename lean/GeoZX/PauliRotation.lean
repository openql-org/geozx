/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-/
import GeoZX.PauliRow
import GeoZX.Synthesis

/-!
Rotations about Pauli axes and the normal form of docs/specifications/pauli-synthesis.md:
every program is a Clifford operator after rotations, for any width and any real phases.
-/

open Finset Matrix

namespace GeoZX.ZX

/-! ### Rotations about an axis -/

section Rotation

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The projector onto `P = 1` plus `exp(iπt)` times the projector onto `P = -1`. -/
noncomputable def rotation (P : Matrix N N ℂ) (t : ℝ) : Matrix N N ℂ :=
  (1 / 2 : ℂ) • (1 + P) + unitPhase t • ((1 / 2 : ℂ) • (1 - P))

omit [Fintype N] in
theorem rotation_eq (P : Matrix N N ℂ) (t : ℝ) :
    rotation P t = ((1 + unitPhase t) / 2) • 1 + ((1 - unitPhase t) / 2) • P := by
  ext i j
  simp only [rotation, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Rotations about one axis add their phases. -/
theorem rotation_mul {P : Matrix N N ℂ} (h : P * P = 1) (s t : ℝ) :
    rotation P s * rotation P t = rotation P (s + t) := by
  simp only [rotation_eq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h,
    unitPhase_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

omit [Fintype N] in
/-- A negative axis reverses the rotation and leaves a global phase. -/
theorem rotation_neg (P : Matrix N N ℂ) (t : ℝ) :
    rotation (-P) t = unitPhase t • rotation P (-t) := by
  have u : unitPhase t * unitPhase (-t) = 1 := by
    rw [← unitPhase_add, add_neg_cancel, unitPhase_zero]
  ext i j
  simp only [rotation_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  linear_combination (-((1 : Matrix N N ℂ) i j) / 2 + P i j / 2) * u

/-- An operator that carries `P` to `Q` carries the rotation about `P` to that about `Q`. -/
theorem rotation_conjugation {g P Q : Matrix N N ℂ} (h : g * P = Q * g) (t : ℝ) :
    g * rotation P t = rotation Q t * g := by
  simp only [rotation_eq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h]

/-- Rotations about commuting axes can be exchanged. -/
theorem rotation_exchange {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : PauliRow ι)
    (h : a.anti b = 0) (s t : ℝ) :
    rotation a.matrix s * rotation b.matrix t = rotation b.matrix t * rotation a.matrix s := by
  have c := PauliRow.commutation a b
  rw [h, sign_zero, one_smul] at c
  exact rotation_conjugation (rotation_conjugation c.symm s).symm t

end Rotation

/-! ### Phase gates -/

variable {n : ℕ}

/-- The Pauli Z on one wire. -/
def zAxis (q : Fin n) : PauliRow (Fin n) := ⟨0, Pi.single q 1, 0⟩

/-- A ZPhase gate is a rotation about Z on its wire, without an extra scalar. -/
theorem z_rotation (q : Fin n) (t : ℝ) :
    onWire q (zMatrix t) = rotation (zAxis q).matrix t := by
  ext a c
  rw [PauliRow.onWire_zMatrix, rotation_eq]
  simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    PauliRow.matrix, zAxis, Matrix.of_apply, add_zero, iPow_zero, one_mul, smul_eq_mul,
    single_dotProduct]
  by_cases h : a = c
  · subst h
    rcases bit_cases (a q) with k | k <;>
      simp only [k, ite_true, sign_zero, sign_one, phaseFactor_at_zero, phaseFactor_one] <;> ring
  · simp [h]

/-- An XPhase gate is a rotation about X on its wire, without an extra scalar. -/
theorem x_rotation (q : Fin n) (t : ℝ) :
    onWire q (xMatrix t) = rotation ((zAxis q).h q).matrix t := by
  have h := rotation_conjugation (PauliRow.h_conjugation (zAxis q) q) t
  rw [xMatrix, ← onWire_mul, ← onWire_mul, z_rotation, h, mul_assoc, onWire_mul,
    hMatrix_mul_self, onWire_one, mul_one]

/-! ### Clifford gates -/

/-- H, CNOT, and phases that are multiples of one half. -/
def Gate.IsClifford : Gate n → Prop
  | .zPhase _ α => ∃ k : ℕ, α = k / 2
  | .xPhase _ α => ∃ k : ℕ, α = k / 2
  | _ => True

/-- Every other gate is a rotation about a Pauli axis. -/
theorem Gate.eq_rotation (g : Gate n) (h : ¬ g.IsClifford) :
    ∃ (P : PauliRow (Fin n)) (t : ℝ), g.matrix = rotation P.matrix t := by
  cases g with
  | h q => exact absurd trivial h
  | cnot c t d => exact absurd trivial h
  | zPhase q α => exact ⟨_, α, z_rotation q α⟩
  | xPhase q α => exact ⟨_, α, x_rotation q α⟩

theorem pull_of_inverse {u v : Matrix (Fin n → Bit) (Fin n → Bit) ℂ} (uv : u * v = 1)
    (vu : v * u = 1) {r s : PauliRow (Fin n)} (h : v * r.matrix = s.matrix * v) :
    r.matrix * u = u * s.matrix := by
  calc r.matrix * u = u * (v * r.matrix) * u := by rw [← mul_assoc, uv, one_mul]
    _ = u * s.matrix * (v * u) := by rw [h]; simp only [mul_assoc]
    _ = u * s.matrix := by rw [vu, mul_one]

/-- An axis moves before a Clifford gate and stays a signed Pauli row. -/
theorem Gate.pull (g : Gate n) (h : g.IsClifford) (r : PauliRow (Fin n)) :
    ∃ s : PauliRow (Fin n), r.matrix * g.matrix = g.matrix * s.matrix := by
  have turn (k : ℕ) : zMatrix (k / 2) * zMatrix ((3 * k : ℕ) / 2) = 1 := by
    have e : ((k : ℝ) / 2 + (3 * k : ℕ) / 2) = 0 + 2 * ((k : ℤ) : ℝ) := by push_cast; ring
    rw [zMatrix_mul, e, zMatrix, funext (phaseFactor_add_two_mul 0 k), ← zMatrix, zMatrix_zero]
  have turn' (k : ℕ) : zMatrix ((3 * k : ℕ) / 2) * zMatrix (k / 2) = 1 := by
    rw [zMatrix_mul, add_comm, ← zMatrix_mul, turn]
  have x_turn {α β : ℝ} (e : zMatrix α * zMatrix β = 1) : xMatrix α * xMatrix β = 1 := by
    rw [xMatrix_mul, xMatrix, ← zMatrix_mul, e, mul_one, hMatrix_mul_self]
  cases g with
  | h q =>
    have e : onWire q hMatrix * onWire q hMatrix = 1 := by
      rw [onWire_mul, hMatrix_mul_self, onWire_one]
    exact ⟨_, pull_of_inverse e e (PauliRow.h_conjugation r q)⟩
  | cnot c t d =>
    have e := cnotMatrix_mul_self d
    exact ⟨_, pull_of_inverse e e (PauliRow.cnot_conjugation r d)⟩
  | zPhase q α =>
    obtain ⟨k, rfl⟩ := h
    refine ⟨_, pull_of_inverse ?_ ?_ (PauliRow.s_turns_conjugation r q (3 * k))⟩ <;>
      simp only [Gate.matrix, onWire_mul, turn, turn', onWire_one]
  | xPhase q α =>
    obtain ⟨k, rfl⟩ := h
    refine ⟨_, pull_of_inverse ?_ ?_ (PauliRow.x_turns_conjugation r q (3 * k))⟩ <;>
      simp only [Gate.matrix, onWire_mul, x_turn (turn k), x_turn (turn' k), onWire_one]

theorem pull_list (l : List (Gate n)) (h : ∀ g ∈ l, g.IsClifford) (r : PauliRow (Fin n)) :
    ∃ s : PauliRow (Fin n), r.matrix * gatesMatrix l = gatesMatrix l * s.matrix := by
  induction l generalizing r with
  | nil => exact ⟨r, by simp [gatesMatrix]⟩
  | cons g l ih =>
    obtain ⟨s, hs⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) r
    obtain ⟨s', hs'⟩ := g.pull (h g List.mem_cons_self) s
    exact ⟨s', by rw [gatesMatrix, ← mul_assoc, hs, mul_assoc, hs', mul_assoc]⟩

/-! ### Normal form -/

/-- The product of rotations; the first one in the list acts first. -/
noncomputable def rotations : List (PauliRow (Fin n) × ℝ) →
    Matrix (Fin n → Bit) (Fin n → Bit) ℂ
  | [] => 1
  | p :: l => rotations l * rotation p.1.matrix p.2

theorem rotations_append (a b : List (PauliRow (Fin n) × ℝ)) :
    rotations (a ++ b) = rotations b * rotations a := by
  induction a with
  | nil => simp [rotations]
  | cons p a ih => simp [rotations, ih, mul_assoc]

open Classical in
/-- **Normal form.** A gate list is its Clifford gates, in their order, after one rotation for
each other gate. No scalar is lost. -/
theorem pauli_rotation_form (l : List (Gate n)) :
    ∃ ρ : List (PauliRow (Fin n) × ℝ),
      ρ.length = (l.filter fun g => ¬ g.IsClifford).length ∧
        gatesMatrix l = gatesMatrix (l.filter fun g => g.IsClifford) * rotations ρ := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], by simp, by simp [gatesMatrix, rotations]⟩
  | append_singleton l g ih =>
    obtain ⟨ρ, len, eq⟩ := ih
    have last (m : List (Gate n)) : gatesMatrix (m ++ [g]) = g.matrix * gatesMatrix m := by
      simp [gatesMatrix_append, gatesMatrix]
    by_cases h : g.IsClifford
    · refine ⟨ρ, by simp [h, len], ?_⟩
      rw [last, eq, List.filter_append, List.filter_singleton]
      simp [h, last, mul_assoc]
    · obtain ⟨P, t, hP⟩ := g.eq_rotation h
      obtain ⟨Q, hQ⟩ := pull_list (l.filter fun g => g.IsClifford)
        (fun k hk => by simpa using (List.mem_filter.1 hk).2) P
      refine ⟨ρ ++ [(Q, t)], by simp [h, len], ?_⟩
      rw [last, eq, hP, List.filter_append, List.filter_singleton, rotations_append,
        ← mul_assoc, ← rotation_conjugation hQ.symm t]
      simp [h, rotations, mul_assoc]

/-- **Emission.** A unitary gate emitted at the inputs conjugates every remaining axis, and its
inverse joins the Clifford operator. -/
theorem emit_gate (C : Matrix (Fin n → Bit) (Fin n → Bit) ℂ) (g : Gate n)
    (f : PauliRow (Fin n) → PauliRow (Fin n))
    (h : ∀ r, g.matrix * r.matrix = (f r).matrix * g.matrix)
    (ρ : List (PauliRow (Fin n) × ℝ)) :
    C * rotations ρ =
      C * g.matrixᴴ * rotations (ρ.map fun p => (f p.1, p.2)) * g.matrix := by
  have move : g.matrix * rotations ρ =
      rotations (ρ.map fun p => (f p.1, p.2)) * g.matrix := by
    induction ρ with
    | nil => simp [rotations]
    | cons p ρ ih =>
      rw [List.map_cons, rotations, rotations, ← mul_assoc, ih, mul_assoc,
        rotation_conjugation (h p.1), mul_assoc]
  rw [mul_assoc _ _ g.matrix, ← move, mul_assoc C, ← mul_assoc _ g.matrix,
    g.adjoint_mul_self, one_mul]

end GeoZX.ZX
