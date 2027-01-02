/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-/
import GeoZX.Program

/-!
Connectivity-constrained routing, from docs/specifications/routing.md, for any width.

The model keeps the contract's gate order: forward SWAPs, one local CNOT, the same SWAPs in
reverse. The path is any admissible one; its length and the way it is found are not used.
-/

open Finset Matrix

namespace GeoZX.ZX

/-! ### Basis maps -/

/-- The matrix of a map on computational basis states. -/
def basisMatrix {n : ℕ} (f : (Fin n → Bit) → Fin n → Bit) :
    Matrix (Fin n → Bit) (Fin n → Bit) ℂ :=
  Matrix.of fun r b => if r = f b then 1 else 0

theorem basisMatrix_mul {n : ℕ} (f g : (Fin n → Bit) → Fin n → Bit) :
    basisMatrix f * basisMatrix g = basisMatrix (f ∘ g) := by
  ext r b
  simp [basisMatrix, Matrix.mul_apply]

theorem basisMatrix_id {n : ℕ} : basisMatrix (id : (Fin n → Bit) → Fin n → Bit) = 1 := by
  ext r b
  simp [basisMatrix, Matrix.one_apply]

theorem cnotMatrix_eq_basisMatrix {n : ℕ} (c t : Fin n) :
    cnotMatrix c t = basisMatrix (cnotMap c t) := rfl

/-- Exchange the bits of two wires and fix every spectator. -/
def swapMap {n : ℕ} (a b : Fin n) (x : Fin n → Bit) : Fin n → Bit :=
  fun j => x (Equiv.swap a b j)

theorem swapMap_involutive {n : ℕ} (a b : Fin n) : swapMap a b ∘ swapMap a b = id := by
  funext x j
  simp [swapMap]

/-- Three alternating CNOTs exchange two wires, on any number of wires. -/
theorem three_cnot_swapMap {n : ℕ} {a b : Fin n} (h : a ≠ b) :
    cnotMap a b ∘ cnotMap b a ∘ cnotMap a b = swapMap a b := by
  have e1 : ∀ x y : Bit, x + (y + x) = y := by decide
  have e2 : ∀ x y : Bit, y + x + y = x := by decide
  funext x j
  by_cases ha : j = a
  · subst ha
    simp [cnotMap, swapMap, h, h.symm, e1]
  · by_cases hb : j = b
    · subst hb
      simp [cnotMap, swapMap, h, h.symm, e1, e2]
    · simp [cnotMap, swapMap, ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Moving the control by a SWAP and back turns CNOT from `b` into CNOT from `a`. -/
theorem swap_conjugates_cnotMap {n : ℕ} {a b t : Fin n} (ha : t ≠ a) (hb : t ≠ b) :
    swapMap a b ∘ cnotMap b t ∘ swapMap a b = cnotMap a t := by
  have st : Equiv.swap a b t = t := Equiv.swap_apply_of_ne_of_ne ha hb
  funext x j
  by_cases hj : j = t
  · subst hj
    simp [swapMap, cnotMap, st]
  · have hs : Equiv.swap a b j ≠ t := fun e => hj (by
      rw [← st] at e
      exact (Equiv.swap a b).injective e)
    simp [swapMap, cnotMap, hj, hs]

/-! ### CNOT direction reversal -/

/-- Two one-qubit maps on distinct wires, with every other wire a spectator. -/
theorem onWire_pair_apply {n : ℕ} {p q : Fin n} (h : p ≠ q) (u v : Matrix Bit Bit ℂ)
    (r c : Fin n → Bit) :
    (onWire p u * onWire q v) r c =
      if ∀ j, j ≠ p → j ≠ q → r j = c j then u (r p) (c p) * v (r q) (c q) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update r p (c p))]
  · have h1 : ∀ j, j ≠ p → r j = Function.update r p (c p) j := fun j hj => by simp [hj]
    have h2 : (∀ j, j ≠ q → Function.update r p (c p) j = c j) ↔
        ∀ j, j ≠ p → j ≠ q → r j = c j := by
      refine forall_congr' fun j => ?_
      by_cases hj : j = p
      · subst hj
        simp
      · simp [hj]
    rw [onWire_apply, onWire_apply, ite_eq_left h1]
    simp only [h2, Function.update_self, Function.update_of_ne h.symm, mul_ite, mul_zero]
  · intro s _ hs
    rw [onWire_apply, onWire_apply]
    by_cases h1 : ∀ j, j ≠ p → r j = s j
    · by_cases h2 : ∀ j, j ≠ q → s j = c j
      · refine absurd (funext fun j => ?_) hs
        by_cases hj : j = p
        · subst hj
          simp [h2 j h]
        · simp [hj, h1 j hj]
      · simp [h2]
    · simp [h1]
  · simp

theorem onWire_comm {n : ℕ} {p q : Fin n} (h : p ≠ q) (u v : Matrix Bit Bit ℂ) :
    onWire p u * onWire q v = onWire q v * onWire p u := by
  ext r c
  have e : (∀ j, j ≠ p → j ≠ q → r j = c j) ↔ ∀ j, j ≠ q → j ≠ p → r j = c j :=
    forall_congr' fun _ => ⟨fun f a b => f b a, fun f a b => f b a⟩
  rw [onWire_pair_apply h, onWire_pair_apply h.symm]
  simp only [e, mul_comm]

theorem hadamard_exchange (x y a b : Bit) :
    hadamard x (a + b) * hadamard y b = hadamard x a * hadamard (y + x) b := by
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
    rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [hadamard_zero_left, hadamard_one_left, h11] <;> ring

/-- Hadamards on both wires exchange the control and target, for any spectators. -/
theorem hadamard_pair_cnot {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    (onWire t hMatrix * onWire c hMatrix) * cnotMatrix t c =
      cnotMatrix c t * (onWire t hMatrix * onWire c hMatrix) := by
  ext r b
  have left : ((onWire t hMatrix * onWire c hMatrix) * cnotMatrix t c) r b =
      (onWire t hMatrix * onWire c hMatrix) r (cnotMap t c b) := by
    simp [Matrix.mul_apply (M := onWire t hMatrix * onWire c hMatrix), cnotMatrix]
  have right : (cnotMatrix c t * (onWire t hMatrix * onWire c hMatrix)) r b =
      (onWire t hMatrix * onWire c hMatrix) (cnotMap c t r) b := by
    have e (s : Fin n → Bit) : r = cnotMap c t s ↔ s = cnotMap c t r :=
      ⟨fun e => by rw [e, cnotMap_involutive h], fun e => by rw [e, cnotMap_involutive h]⟩
    rw [Matrix.mul_apply]
    simp only [cnotMatrix, Matrix.of_apply, e, ite_mul, one_mul, zero_mul]
    simp
  rw [left, right, onWire_pair_apply h.symm, onWire_pair_apply h.symm]
  have e : (∀ j, j ≠ t → j ≠ c → r j = cnotMap t c b j) ↔
      ∀ j, j ≠ t → j ≠ c → cnotMap c t r j = b j := by
    refine forall_congr' fun j => forall_congr' fun h1 => forall_congr' fun h2 => ?_
    simp [cnotMap, h1, h2]
  simp only [e]
  congr 1
  have k := hadamard_exchange (r c) (r t) (b c) (b t)
  simp only [cnotMap, hMatrix, Matrix.of_apply, Function.update_self,
    Function.update_of_ne h.symm, Function.update_of_ne h]
  rw [mul_comm, k, mul_comm]

/-! ### Native lowering -/

section Lowering

variable {n : ℕ} (native : Fin n → Fin n → Prop) [DecidableRel native]

/-- A CNOT must follow a native direction; one-qubit gates are always available. -/
def Gate.IsNative (native : Fin n → Fin n → Prop) : Gate n → Prop
  | .cnot c t _ => native c t
  | _ => True

/-- Whether a gate is a CNOT, for counting. -/
def Gate.isCnot : Gate n → Bool
  | .cnot _ _ _ => true
  | _ => false

/-- Keep a native CNOT; otherwise conjugate the reverse CNOT by H on both wires.
Equal operands are not a CNOT and are excluded by the hypotheses below. -/
def lowerCnot (c t : Fin n) : List (Gate n) :=
  if h : c = t then []
  else if native c t then [.cnot c t h]
  else [.h c, .h t, .cnot t c (Ne.symm h), .h c, .h t]

/-- A CNOT lowered to a native direction keeps its exact matrix. -/
theorem lowerCnot_matrix {c t : Fin n} (h : c ≠ t) :
    gatesMatrix (lowerCnot native c t) = cnotMatrix c t := by
  unfold lowerCnot
  rw [dite_eq_right h]
  split_ifs
  · simp [gatesMatrix, Gate.matrix]
  · simp only [gatesMatrix, Gate.matrix, one_mul]
    rw [hadamard_pair_cnot h, mul_assoc, mul_assoc, ← mul_assoc (onWire t hMatrix * _),
      mul_assoc (onWire t hMatrix), onWire_comm h, ← mul_assoc (onWire t hMatrix), onWire_mul,
      hMatrix_mul_self, onWire_one, one_mul, onWire_mul, hMatrix_mul_self, onWire_one, mul_one]

/-- A lowered CNOT uses a native direction if one of the two directions is native. -/
theorem lowerCnot_native {c t : Fin n} (h : native c t ∨ native t c) :
    ∀ g ∈ lowerCnot native c t, g.IsNative native := by
  unfold lowerCnot
  split_ifs with h1 h2
  · simp
  · simpa [Gate.IsNative] using h2
  · simpa [Gate.IsNative] using h.resolve_left h2

theorem lowerCnot_count {c t : Fin n} (h : c ≠ t) :
    (lowerCnot native c t).countP Gate.isCnot = 1 := by
  unfold lowerCnot
  rw [dite_eq_right h]
  split_ifs <;> rfl

/-- A SWAP as three CNOTs, each lowered to a native direction. -/
def lowerSwap (a b : Fin n) : List (Gate n) :=
  lowerCnot native a b ++ lowerCnot native b a ++ lowerCnot native a b

/-- Direction lowering inside a SWAP leaves exactly the wire exchange. -/
theorem lowerSwap_matrix {a b : Fin n} (h : a ≠ b) :
    gatesMatrix (lowerSwap native a b) = basisMatrix (swapMap a b) := by
  rw [lowerSwap, gatesMatrix_append, gatesMatrix_append, lowerCnot_matrix native h,
    lowerCnot_matrix native h.symm]
  simp only [cnotMatrix_eq_basisMatrix, basisMatrix_mul, three_cnot_swapMap h]

/-! ### Paths -/

/-- Consecutive pairs of a vertex list. -/
def steps : List (Fin n) → List (Fin n × Fin n)
  | x :: y :: l => (x, y) :: steps (y :: l)
  | _ => []

/-- SWAPs along given pairs, in list order. -/
def swapsAlong (l : List (Fin n × Fin n)) : List (Gate n) :=
  l.flatMap fun p => lowerSwap native p.1 p.2

/-- Move the control `c` through `via`, apply CNOT next to `t`, and undo the moves in
reverse order. An empty `via` is an already adjacent CNOT. -/
def routeCnot (c : Fin n) (via : List (Fin n)) (t : Fin n) : List (Gate n) :=
  swapsAlong native (steps (c :: via)) ++
    lowerCnot native ((c :: via).getLast (List.cons_ne_nil _ _)) t ++
    swapsAlong native (steps (c :: via)).reverse

theorem routeCnot_cons (c m : Fin n) (via : List (Fin n)) (t : Fin n) :
    routeCnot native c (m :: via) t =
      lowerSwap native c m ++ routeCnot native m via t ++ lowerSwap native c m := by
  simp [routeCnot, steps, swapsAlong]

/-- Vertices weakly connected step by step from `c`, ending next to `t` and avoiding `t`. -/
def Admissible (native : Fin n → Fin n → Prop) : Fin n → List (Fin n) → Fin n → Prop
  | c, [], t => (native c t ∨ native t c) ∧ c ≠ t
  | c, m :: via, t => (native c m ∨ native m c) ∧ c ≠ m ∧ c ≠ t ∧ Admissible native m via t

omit [DecidableRel native] in
theorem Admissible.ne {native : Fin n → Fin n → Prop} {c t : Fin n} {via : List (Fin n)}
    (h : Admissible native c via t) : c ≠ t := by
  cases via with
  | nil => exact h.2
  | cons m via => exact h.2.2.1

/-- A routed CNOT is exactly the logical CNOT on the original wires: every intermediate and
spectator wire is restored, with no scalar. -/
theorem routeCnot_matrix {c t : Fin n} {via : List (Fin n)} (h : Admissible native c via t) :
    gatesMatrix (routeCnot native c via t) = cnotMatrix c t := by
  induction via generalizing c with
  | nil => simpa [routeCnot, steps, swapsAlong] using lowerCnot_matrix native h.2
  | cons m via ih =>
    obtain ⟨_, hcm, hct, hm⟩ := h
    rw [routeCnot_cons, gatesMatrix_append, gatesMatrix_append, ih hm,
      lowerSwap_matrix native hcm]
    simp only [cnotMatrix_eq_basisMatrix, basisMatrix_mul]
    rw [swap_conjugates_cnotMap hct.symm hm.ne.symm]

/-- The forward moves followed by the reversed moves act as the identity. -/
theorem swaps_restore (l : List (Fin n × Fin n)) (h : ∀ p ∈ l, p.1 ≠ p.2) :
    gatesMatrix (swapsAlong native l ++ swapsAlong native l.reverse) = 1 := by
  induction l with
  | nil => simp [swapsAlong, gatesMatrix]
  | cons p l ih =>
    have e : swapsAlong native (p :: l) ++ swapsAlong native (p :: l).reverse =
        lowerSwap native p.1 p.2 ++ (swapsAlong native l ++ swapsAlong native l.reverse) ++
          lowerSwap native p.1 p.2 := by
      simp [swapsAlong]
    rw [e, gatesMatrix_append, gatesMatrix_append, ih fun q hq => h q (by simp [hq]), one_mul,
      lowerSwap_matrix native (h p (by simp)), basisMatrix_mul, swapMap_involutive,
      basisMatrix_id]

theorem lowerSwap_native {a b : Fin n} (h : native a b ∨ native b a) :
    ∀ g ∈ lowerSwap native a b, g.IsNative native := by
  intro g hg
  simp only [lowerSwap, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact lowerCnot_native native h g hg
  · exact lowerCnot_native native h.symm g hg
  · exact lowerCnot_native native h g hg

/-- Every CNOT along an admissible path has a native direction. -/
theorem routeCnot_native {c t : Fin n} {via : List (Fin n)} (h : Admissible native c via t) :
    ∀ g ∈ routeCnot native c via t, g.IsNative native := by
  induction via generalizing c with
  | nil => simpa [routeCnot, steps, swapsAlong] using lowerCnot_native native h.1
  | cons m via ih =>
    intro g hg
    simp only [routeCnot_cons, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact lowerSwap_native native h.1 g hg
    · exact ih h.2.2.2 g hg
    · exact lowerSwap_native native h.1 g hg

/-- With `d - 1` intermediate vertices the routed CNOT uses `1 + 6(d-1)` CNOTs. -/
theorem routeCnot_count {c t : Fin n} {via : List (Fin n)} (h : Admissible native c via t) :
    (routeCnot native c via t).countP Gate.isCnot = 1 + 6 * via.length := by
  induction via generalizing c with
  | nil => simpa [routeCnot, steps, swapsAlong] using lowerCnot_count native h.2
  | cons m via ih =>
    obtain ⟨_, hcm, _, hm⟩ := h
    simp only [routeCnot_cons, lowerSwap, List.countP_append, ih hm,
      lowerCnot_count native hcm, lowerCnot_count native hcm.symm, List.length_cons]
    ring

omit [DecidableRel native] in
/-- Weak connectivity suffices for an admissible path between distinct wires. -/
theorem exists_admissible (irreflexive : ∀ q, ¬native q q) {c t : Fin n}
    (reach : Relation.ReflTransGen (fun a b => native a b ∨ native b a) c t) (h : c ≠ t) :
    ∃ via, Admissible native c via t := by
  revert h
  induction reach using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun h => absurd rfl h
  | @head c m step _ ih =>
    intro h
    by_cases hm : m = t
    · subst hm
      exact ⟨[], step, h⟩
    · obtain ⟨via, hv⟩ := ih hm
      refine ⟨m :: via, step, ?_, h, hv⟩
      rintro rfl
      exact step.elim (irreflexive _) (irreflexive _)

/-! ### Whole programs -/

/-- Replace each CNOT by its routed form, given intermediate vertices for each pair. -/
def routeGate (via : Fin n → Fin n → List (Fin n)) : Gate n → List (Gate n)
  | .cnot c t _ => routeCnot native c (via c t) t
  | g => [g]

/-- Route every gate in order and keep the complete scalar. -/
def Program.route (via : Fin n → Fin n → List (Fin n)) (p : Program n) : Program n where
  gates := p.gates.flatMap (routeGate native via)
  scalar := p.scalar

/-- Every requested CNOT has an admissible path. -/
def Program.Routable (native : Fin n → Fin n → Prop) (via : Fin n → Fin n → List (Fin n))
    (p : Program n) : Prop :=
  ∀ c t d, Gate.cnot c t d ∈ p.gates → Admissible native c (via c t) t

/-- **Routing correctness.** The complete matrix is unchanged, scalar included, on the same
ordered wires. -/
theorem Program.route_matrix (via : Fin n → Fin n → List (Fin n)) (p : Program n)
    (h : p.Routable native via) : (p.route native via).matrix = p.matrix := by
  have key : ∀ l : List (Gate n),
      (∀ c t d, Gate.cnot c t d ∈ l → Admissible native c (via c t) t) →
        gatesMatrix (l.flatMap (routeGate native via)) = gatesMatrix l := by
    intro l
    induction l with
    | nil => simp
    | cons g l ih =>
      intro hl
      have one : gatesMatrix (routeGate native via g) = g.matrix := by
        cases g with
        | cnot c t d => exact routeCnot_matrix native (hl c t d (by simp))
        | h q => simp [routeGate, gatesMatrix]
        | zPhase q α => simp [routeGate, gatesMatrix]
        | xPhase q α => simp [routeGate, gatesMatrix]
      rw [List.flatMap_cons, gatesMatrix_append, one,
        ih fun c t d hm => hl c t d (List.mem_cons_of_mem _ hm), gatesMatrix]
  rw [Program.matrix, Program.matrix, Program.route, key p.gates h]

/-- Every CNOT of the routed program has a native direction. -/
theorem Program.route_native (via : Fin n → Fin n → List (Fin n)) (p : Program n)
    (h : p.Routable native via) : ∀ g ∈ (p.route native via).gates, g.IsNative native := by
  intro g hg
  obtain ⟨s, hs, hg⟩ := List.mem_flatMap.1 hg
  cases s with
  | cnot c t d => exact routeCnot_native native (h c t d hs) g hg
  | h q => simp only [routeGate, List.mem_singleton] at hg; subst hg; trivial
  | zPhase q α => simp only [routeGate, List.mem_singleton] at hg; subst hg; trivial
  | xPhase q α => simp only [routeGate, List.mem_singleton] at hg; subst hg; trivial

omit [DecidableRel native] in
/-- If the operands of every CNOT are weakly connected, suitable paths exist. -/
theorem Program.exists_routable (irreflexive : ∀ q, ¬native q q) (p : Program n)
    (reach : ∀ c t d, Gate.cnot c t d ∈ p.gates →
      Relation.ReflTransGen (fun a b => native a b ∨ native b a) c t) :
    ∃ via, p.Routable native via := by
  classical
  refine ⟨fun c t => if h : ∃ via, Admissible native c via t then h.choose else [], ?_⟩
  intro c t d hm
  have h := exists_admissible native irreflexive (reach c t d hm) d
  simp only [dite_eq_left h]
  exact h.choose_spec

end Lowering

end GeoZX.ZX
