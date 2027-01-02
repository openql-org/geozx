/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-/
import GeoZX.CutRank
import GeoZX.PauliRow

/-!
Stabilizer/destabilizer tableaus, from docs/specifications/stabilizer.md. A tableau denotes
the rank-one density operator of any normalized vector that its stabilizer rows fix.
-/

open Finset Matrix

namespace GeoZX.ZX

/-- Dual destabilizer rows and stabilizer generators. -/
structure Tableau (ι : Type*) where
  destabilizer : ι → PauliRow ι
  stabilizer : ι → PauliRow ι

namespace Tableau

open PauliRow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The commutation relations of a tableau: row `i` anticommutes only with its partner. -/
structure Dual (T : Tableau ι) : Prop where
  dd : ∀ i j, (T.destabilizer i).anti (T.destabilizer j) = 0
  ss : ∀ i j, (T.stabilizer i).anti (T.stabilizer j) = 0
  ds : ∀ i j, (T.destabilizer i).anti (T.stabilizer j) = if i = j then 1 else 0

omit [DecidableEq ι] in
/-- Every stabilizer row fixes the vector. -/
def Stabilizes (T : Tableau ι) (ψ : (ι → Bit) → ℂ) : Prop :=
  ∀ i, (T.stabilizer i).matrix *ᵥ ψ = ψ

/-- The `2n` rows span: a row commuting with all of them has no X or Z factor. -/
theorem Dual.separates {T : Tableau ι} (h : T.Dual) (r : PauliRow ι)
    (hd : ∀ i, r.anti (T.destabilizer i) = 0) (hs : ∀ i, r.anti (T.stabilizer i) = 0) :
    r.x = 0 ∧ r.z = 0 := by
  let L : (ι → Bit) × (ι → Bit) → (ι → Bit) × (ι → Bit) := fun w =>
    (fun j => (⟨w.1, w.2, 0⟩ : PauliRow ι).anti (T.destabilizer j),
      fun j => (⟨w.1, w.2, 0⟩ : PauliRow ι).anti (T.stabilizer j))
  let R : (ι → Bit) × (ι → Bit) → (ι → Bit) × (ι → Bit) := fun c =>
    (∑ i, (c.1 i • (T.stabilizer i).x + c.2 i • (T.destabilizer i).x),
      ∑ i, (c.1 i • (T.stabilizer i).z + c.2 i • (T.destabilizer i).z))
  have comb (c : (ι → Bit) × (ι → Bit)) (s : PauliRow ι) :
      (⟨(R c).1, (R c).2, 0⟩ : PauliRow ι).anti s =
        ∑ i, (c.1 i * (T.stabilizer i).anti s + c.2 i * (T.destabilizer i).anti s) := by
    simp only [anti, R, sum_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have LR : Function.LeftInverse L R := fun c => by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · change (⟨(R c).1, (R c).2, 0⟩ : PauliRow ι).anti (T.destabilizer j) = _
      rw [comb]
      simp [h.dd, anti_comm (T.stabilizer _), h.ds]
    · change (⟨(R c).1, (R c).2, 0⟩ : PauliRow ι).anti (T.stabilizer j) = _
      rw [comb]
      simp [h.ss, h.ds]
  obtain ⟨c, hc⟩ := Finite.injective_iff_surjective.1 LR.injective (r.x, r.z)
  have zero : c = 0 := by
    rw [← LR c, hc]
    exact Prod.ext (funext hd) (funext hs)
  rw [zero] at hc
  have e : R 0 = 0 := by simp [R]
  rw [e] at hc
  exact ⟨(congrArg Prod.fst hc).symm, (congrArg Prod.snd hc).symm⟩

/-- Multiply the listed stabilizer rows, starting from the identity. -/
def product (T : Tableau ι) (l : List ι) : PauliRow ι :=
  l.foldl (fun r i => r.mul (T.stabilizer i)) PauliRow.one

omit [DecidableEq ι] in
theorem product_append (T : Tableau ι) (l : List ι) (i : ι) :
    T.product (l ++ [i]) = (T.product l).mul (T.stabilizer i) := by
  simp [product]

omit [DecidableEq ι] in
theorem product_anti (T : Tableau ι) (l : List ι) (r : PauliRow ι) :
    (T.product l).anti r = (l.map fun i => (T.stabilizer i).anti r).sum := by
  induction l using List.reverseRecOn with
  | nil => simp [product, PauliRow.one, anti]
  | append_singleton l i ih => simp [product_append, mul_anti, ih]

theorem Stabilizes.product {T : Tableau ι} {ψ : (ι → Bit) → ℂ} (h : T.Stabilizes ψ)
    (l : List ι) : (T.product l).matrix *ᵥ ψ = ψ := by
  induction l using List.reverseRecOn with
  | nil => simp [Tableau.product, one_matrix]
  | append_singleton l i ih => rw [product_append, mul_matrix, ← mulVec_mulVec, h i, ih]

/-- When no stabilizer anticommutes with an observable, the stabilizers whose partners
anticommute with it multiply to the same X and Z factors. -/
theorem deterministic_factors {T : Tableau ι} (h : T.Dual) (P : PauliRow ι)
    (commute : ∀ i, (T.stabilizer i).anti P = 0) (l : List ι) (nodup : l.Nodup)
    (mem : ∀ i, i ∈ l ↔ (T.destabilizer i).anti P = 1) :
    (T.product l).x = P.x ∧ (T.product l).z = P.z := by
  have two : ∀ r : Bit, r + r = 0 := by decide
  have sum (r : PauliRow ι) :
      (T.product l).anti r = ∑ i ∈ l.toFinset, (T.stabilizer i).anti r := by
    rw [product_anti, List.sum_toFinset _ nodup]
  have key := h.separates (P.mul (T.product l)) (fun j => ?_) (fun j => ?_)
  · constructor
    · have k : P.x + (T.product l).x = 0 := key.1
      rw [eq_comm, ← sub_eq_zero, sub_eq_add_neg, neg_eq_of_add_eq_zero_left (bits_add_self _), k]
    · have k : P.z + (T.product l).z = 0 := key.2
      rw [eq_comm, ← sub_eq_zero, sub_eq_add_neg, neg_eq_of_add_eq_zero_left (bits_add_self _), k]
  · rw [mul_anti, sum]
    simp only [anti_comm (T.stabilizer _) (T.destabilizer j), h.ds, Finset.sum_ite_eq,
      List.mem_toFinset, mem]
    rw [anti_comm P]
    rcases bit_cases ((T.destabilizer j).anti P) with e | e <;> simp [e, two]
  · rw [mul_anti, sum, anti_comm P, commute]
    simp [h.ss]

/-- The deterministic value: the exponent difference between the observable and the product. -/
theorem deterministic_value {T : Tableau ι} (h : T.Dual) {ψ : (ι → Bit) → ℂ}
    (hψ : T.Stabilizes ψ) (P : PauliRow ι) (commute : ∀ i, (T.stabilizer i).anti P = 0)
    (l : List ι) (nodup : l.Nodup) (mem : ∀ i, i ∈ l ↔ (T.destabilizer i).anti P = 1) :
    P.matrix *ᵥ ψ = iPow (P.phase - (T.product l).phase) • ψ := by
  obtain ⟨hx, hz⟩ := deterministic_factors h P commute l nodup mem
  have e : P.matrix = iPow (P.phase - (T.product l).phase) • (T.product l).matrix := by
    ext a c
    have p : iPow P.phase =
        iPow (P.phase - (T.product l).phase) * iPow (T.product l).phase := by
      rw [← iPow_add, sub_add_cancel]
    simp only [matrix, Matrix.smul_apply, Matrix.of_apply, hx, hz, smul_eq_mul, p]
    split_ifs
    · ring
    · simp
  rw [e, smul_mulVec, hψ.product]

/-- For an observable that squares to one, that value is a sign. -/
theorem deterministic_sign {T : Tableau ι} (h : T.Dual) {ψ : (ι → Bit) → ℂ}
    (hψ : T.Stabilizes ψ) (nonzero : ψ ≠ 0) (P : PauliRow ι) (square : P.matrix * P.matrix = 1)
    (commute : ∀ i, (T.stabilizer i).anti P = 0) (l : List ι) (nodup : l.Nodup)
    (mem : ∀ i, i ∈ l ↔ (T.destabilizer i).anti P = 1) :
    iPow (P.phase - (T.product l).phase) = 1 ∨ iPow (P.phase - (T.product l).phase) = -1 := by
  have v := deterministic_value h hψ P commute l nodup mem
  set c := iPow (P.phase - (T.product l).phase)
  have e : (c * c) • ψ = ψ := by
    rw [mul_smul, ← v, ← mulVec_smul, ← v, mulVec_mulVec, square, one_mulVec]
  obtain ⟨b, hb⟩ := Function.ne_iff.1 nonzero
  have eb := congrFun e b
  simp only [Pi.smul_apply, smul_eq_mul] at eb
  exact mul_self_eq_one_iff.1 (mul_right_cancel₀ hb (by rw [eb, one_mul]))

/-- Expectation `⟨ψ|P|ψ⟩`. -/
noncomputable def expectation (ψ : (ι → Bit) → ℂ) (P : Matrix (ι → Bit) (ι → Bit) ℂ) : ℂ :=
  star ψ ⬝ᵥ (P *ᵥ ψ)

/-- An anticommuting stabilizer makes the expectation vanish. -/
theorem random_value {T : Tableau ι} {ψ : (ι → Bit) → ℂ} (hψ : T.Stabilizes ψ)
    (P : PauliRow ι) {j : ι} (hj : (T.stabilizer j).anti P = 1) :
    expectation ψ P.matrix = 0 := by
  have c : P.matrix * (T.stabilizer j).matrix = -((T.stabilizer j).matrix * P.matrix) := by
    rw [commutation, anti_comm, hj, sign_one, neg_one_smul]
  have e : expectation ψ P.matrix = -expectation ψ P.matrix := by
    calc expectation ψ P.matrix
        = star ((T.stabilizer j).matrix *ᵥ ψ) ⬝ᵥ
            (P.matrix *ᵥ ((T.stabilizer j).matrix *ᵥ ψ)) := by rw [hψ j, expectation]
      _ = -expectation ψ P.matrix := by
          rw [mulVec_mulVec, c, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mul_neg,
            ← mul_assoc, adjoint_mul_self, one_mul, neg_mulVec, dotProduct_neg, expectation]
  exact self_eq_neg.1 e

/-! ### Selected measurement branches -/

/-- The unnormalized branch `(1 + (-1)^o P)/2`. -/
noncomputable def branch (P : PauliRow ι) (o : Bit) : Matrix (ι → Bit) (ι → Bit) ℂ :=
  (1 / 2 : ℂ) • (1 + sign o • P.matrix)

/-- A deterministic observable leaves the state or annihilates it. -/
theorem certain_branch {ψ : (ι → Bit) → ℂ} (P : PauliRow ι) (s o : Bit)
    (h : P.matrix *ᵥ ψ = sign s • ψ) : branch P o *ᵥ ψ = if s = o then ψ else 0 := by
  rw [branch, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, h]
  funext b
  rcases bit_cases s with rfl | rfl <;> rcases bit_cases o with rfl | rfl <;>
    simp [sign] <;> ring

/-- Replace the pivot pair and multiply the other rows that anticommute with `P`. -/
def postselect (T : Tableau ι) (p : ι) (P : PauliRow ι) (o : Bit) : Tableau ι where
  destabilizer i := if i = p then T.stabilizer p else
    if (T.destabilizer i).anti P = 1 then (T.destabilizer i).mul (T.stabilizer p)
      else T.destabilizer i
  stabilizer i := if i = p then ⟨P.x, P.z, P.phase + double o⟩ else
    if (T.stabilizer i).anti P = 1 then (T.stabilizer i).mul (T.stabilizer p)
      else T.stabilizer i

/-- The measurement update keeps the commutation relations of the tableau. -/
theorem Dual.postselect {T : Tableau ι} (h : T.Dual) {p : ι} {P : PauliRow ι}
    (hp : (T.stabilizer p).anti P = 1) (o : Bit) : (T.postselect p P o).Dual := by
  have two : (1 + 1 : Bit) = 0 := rfl
  have twice : ∀ r : Bit, r + r = 0 := by decide
  have sd (i j : ι) : (T.stabilizer i).anti (T.destabilizer j) = if j = i then 1 else 0 := by
    rw [anti_comm, h.ds]
  let P' : PauliRow ι := ⟨P.x, P.z, P.phase + double o⟩
  have right (r : PauliRow ι) : r.anti P' = r.anti P := rfl
  have left (r : PauliRow ι) : P'.anti r = r.anti P := by rw [anti_comm, right]
  let c : PauliRow ι → PauliRow ι := fun r =>
    if r.anti P = 1 then r.mul (T.stabilizer p) else r
  have cl (a b : PauliRow ι) :
      (c a).anti b = a.anti b + a.anti P * (T.stabilizer p).anti b := by
    simp only [c]
    rcases bit_cases (a.anti P) with e | e <;> simp [e, mul_anti]
  have cr (a b : PauliRow ι) :
      a.anti (c b) = a.anti b + b.anti P * a.anti (T.stabilizer p) := by
    rw [anti_comm, cl, anti_comm b, anti_comm (T.stabilizer p)]
  have dest (i : ι) : (T.postselect p P o).destabilizer i =
      if i = p then T.stabilizer p else c (T.destabilizer i) := rfl
  have stab (i : ι) : (T.postselect p P o).stabilizer i =
      if i = p then P' else c (T.stabilizer i) := rfl
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [dest, dest]
    by_cases a : i = p <;> by_cases b : j = p <;> simp [a, b, cl, cr, h.dd, h.ss, h.ds, sd]
  · rw [stab, stab]
    by_cases a : i = p <;> by_cases b : j = p
    · simp only [a, b, ite_true]
      exact anti_self P'
    · simp [a, b, left, cl, hp, twice]
    · simp [a, b, right, cl, hp, twice]
    · simp [a, b, cl, cr, h.ss]
  · rw [dest, stab]
    by_cases a : i = p <;> by_cases b : j = p
    · simp [a, b, right, hp]
    · simp [a, b, Ne.symm b, cr, h.ss]
    · have ne : i ≠ j := fun e => a (e.trans b)
      simp only [a, b, ite_true, ite_false, right, cl, hp, mul_one]
      rcases bit_cases ((T.destabilizer i).anti P) with e | e <;> simp [e, two]
    · simp [a, b, cl, cr, h.ss, h.ds]

/-- The updated generators fix the selected branch. -/
theorem Stabilizes.postselect {T : Tableau ι} {ψ : (ι → Bit) → ℂ} (hψ : T.Stabilizes ψ)
    {p : ι} {P : PauliRow ι} (square : P.matrix * P.matrix = 1)
    (hp : (T.stabilizer p).anti P = 1) (o : Bit) :
    (T.postselect p P o).Stabilizes (branch P o *ᵥ ψ) := by
  have two : (1 + 1 : Bit) = 0 := rfl
  have pass (r : PauliRow ι) (hr : r.anti P = 0) (fix : r.matrix *ᵥ ψ = ψ) :
      r.matrix *ᵥ (branch P o *ᵥ ψ) = branch P o *ᵥ ψ := by
    have c : r.matrix * branch P o = branch P o * r.matrix := by
      simp only [branch, mul_add, add_mul, mul_one, one_mul, Matrix.mul_smul,
        Matrix.smul_mul]
      rw [commutation r P, hr, sign_zero, one_smul]
    rw [mulVec_mulVec, c, ← mulVec_mulVec, fix]
  intro i
  simp only [Tableau.postselect]
  split_ifs with a b
  · have e : (⟨P.x, P.z, P.phase + double o⟩ : PauliRow ι).matrix = sign o • P.matrix := by
      ext a c
      simp only [matrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, iPow_add, iPow_double]
      split_ifs
      · ring
      · simp
    have c : (sign o • P.matrix) * branch P o = branch P o := by
      simp only [branch, Matrix.mul_smul, mul_add, mul_one, Matrix.smul_mul, square, smul_smul,
        sign_mul_self, one_smul]
      rw [add_comm]
    rw [e, mulVec_mulVec, c]
  · refine pass _ (by rw [mul_anti, b, hp, two]) ?_
    rw [mul_matrix, ← mulVec_mulVec, hψ p, hψ i]
  · exact pass _ ((bit_cases _).resolve_right b) (hψ i)

/-- Each branch of a random observable has probability one half. -/
theorem random_probability {T : Tableau ι} {ψ : (ι → Bit) → ℂ} (hψ : T.Stabilizes ψ)
    {p : ι} {P : PauliRow ι} (square : P.matrix * P.matrix = 1) (hermitian : P.matrixᴴ = P.matrix)
    (hp : (T.stabilizer p).anti P = 1) (o : Bit) :
    star (branch P o *ᵥ ψ) ⬝ᵥ (branch P o *ᵥ ψ) = 1 / 2 * (star ψ ⬝ᵥ ψ) := by
  have star_sign : star (sign o) = sign o := by
    rcases bit_cases o with rfl | rfl <;> simp [sign]
  have adj : (branch P o)ᴴ = branch P o := by
    simp only [branch, conjTranspose_smul, conjTranspose_add, conjTranspose_one, hermitian,
      star_sign]
    simp
  have idem : branch P o * branch P o = branch P o := by
    simp only [branch, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_one, one_mul,
      square]
    ext a c
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    linear_combination (1 / 4 * (1 : Matrix (ι → Bit) (ι → Bit) ℂ) a c) * sign_mul_self o
  have zero := random_value hψ P hp
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, adj, idem, branch, smul_mulVec, add_mulVec,
    one_mulVec, smul_mulVec, dotProduct_smul, dotProduct_add, dotProduct_smul]
  change (1 / 2 : ℂ) • (star ψ ⬝ᵥ ψ + sign o • expectation ψ P.matrix) = _
  rw [zero, smul_zero, add_zero, smul_eq_mul]

/-! ### Initialization and gates -/

/-- Destabilizers `X_i` and stabilizers `Z_i`. -/
def zero (ι : Type*) [DecidableEq ι] : Tableau ι where
  destabilizer i := ⟨Pi.single i 1, 0, 0⟩
  stabilizer i := ⟨0, Pi.single i 1, 0⟩

/-- The initial tableau satisfies the commutation relations. -/
theorem zero_dual : (zero ι).Dual := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp [zero, anti]
  · simp [zero, anti]
  · simp [zero, anti, Pi.single_apply, eq_comm (a := j)]

/-- The initial tableau describes `|0...0⟩`. -/
theorem zero_stabilizes : (zero ι).Stabilizes fun b => if b = 0 then 1 else 0 := by
  intro i
  funext b
  simp [zero, matrix, mulVec, dotProduct, iPow_zero, sign_zero]

/-- Apply one row update to every row. -/
def update (T : Tableau ι) (f : PauliRow ι → PauliRow ι) : Tableau ι :=
  ⟨fun i => f (T.destabilizer i), fun i => f (T.stabilizer i)⟩

/-- Row updates that keep commutation parities keep the relations of the tableau. -/
theorem Dual.update {T : Tableau ι} (h : T.Dual) {f : PauliRow ι → PauliRow ι}
    (hf : ∀ a b, (f a).anti (f b) = a.anti b) : (T.update f).Dual :=
  ⟨fun i j => (hf _ _).trans (h.dd i j), fun i j => (hf _ _).trans (h.ss i j),
    fun i j => (hf _ _).trans (h.ds i j)⟩

/-- A row update that conjugates by `U` tracks the state `U ψ`. The hypotheses are proved for
H, ZPhase, XPhase and CNOT in PauliRow.lean. -/
theorem Stabilizes.update {T : Tableau ι} {ψ : (ι → Bit) → ℂ} (h : T.Stabilizes ψ)
    {f : PauliRow ι → PauliRow ι} {U : Matrix (ι → Bit) (ι → Bit) ℂ}
    (conjugation : ∀ r, U * r.matrix = (f r).matrix * U) : (T.update f).Stabilizes (U *ᵥ ψ) := by
  intro i
  change (f (T.stabilizer i)).matrix *ᵥ _ = _
  rw [mulVec_mulVec, ← conjugation, ← mulVec_mulVec, h i]

/-! ### Equality of states and unitaries -/

theorem expectation_row (ψ : (ι → Bit) → ℂ) (x z : ι → Bit) :
    expectation ψ (⟨x, z, 0⟩ : PauliRow ι).matrix =
      ∑ c, star (ψ (c + x)) * ψ c * sign (z ⬝ᵥ c) := by
  simp only [expectation, dotProduct, mulVec, matrix, Matrix.of_apply, Finset.mul_sum,
    iPow_zero, one_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (c + x)]
  · simp
    ring
  · intro a _ h
    simp [h]
  · simp

/-- Pauli expectations determine every entry of a density operator. -/
theorem expectations_determine {ψ φ : (ι → Bit) → ℂ}
    (h : ∀ P : PauliRow ι, expectation ψ P.matrix = expectation φ P.matrix) (a b : ι → Bit) :
    ψ a * star (ψ b) = φ a * star (φ b) := by
  have inv (χ : (ι → Bit) → ℂ) :
      ∑ z : ι → Bit, sign (a ⬝ᵥ z) * expectation χ (⟨a + b, z, 0⟩ : PauliRow ι).matrix =
        (2 : ℂ) ^ Fintype.card ι * (χ a * star (χ b)) := by
    simp only [expectation_row, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e (c : ι → Bit) : ∑ z : ι → Bit, sign (a ⬝ᵥ z) *
        (star (χ (c + (a + b))) * χ c * sign (z ⬝ᵥ c)) =
          star (χ (c + (a + b))) * χ c * if a = c then (2 : ℂ) ^ Fintype.card ι else 0 := by
      rw [← character_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by rw [dotProduct_comm z]; ring
    simp only [e, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← add_assoc, bits_add_self, zero_add]
    ring
  have two : (2 : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
  apply mul_left_cancel₀ two
  rw [← inv, ← inv]
  exact Finset.sum_congr rfl fun z _ => by rw [h]

/-- **A tableau determines its density state.** Normalized vectors fixed by the same
stabilizers have the same density operator. -/
theorem density_unique {T : Tableau ι} (h : T.Dual) {ψ φ : (ι → Bit) → ℂ}
    (hψ : T.Stabilizes ψ) (hφ : T.Stabilizes φ) (nψ : star ψ ⬝ᵥ ψ = 1) (nφ : star φ ⬝ᵥ φ = 1)
    (a b : ι → Bit) : ψ a * star (ψ b) = φ a * star (φ b) := by
  refine expectations_determine (fun P => ?_) a b
  by_cases c : ∀ i, (T.stabilizer i).anti P = 0
  · let l := (univ.filter fun i => (T.destabilizer i).anti P = 1).toList
    have nodup : l.Nodup := Finset.nodup_toList _
    have mem (i : ι) : i ∈ l ↔ (T.destabilizer i).anti P = 1 := by simp [l]
    rw [expectation, expectation, deterministic_value h hψ P c l nodup mem,
      deterministic_value h hφ P c l nodup mem, dotProduct_smul, dotProduct_smul, nψ, nφ]
  · push Not at c
    obtain ⟨j, hj⟩ := c
    have hj : (T.stabilizer j).anti P = 1 := (bit_cases _).resolve_left hj
    rw [random_value hψ P hj, random_value hφ P hj]

/-- A matrix commuting with every `X_i` and `Z_i` is a scalar. -/
theorem scalar_of_commute (W : Matrix (ι → Bit) (ι → Bit) ℂ)
    (hx : ∀ i, W * ((zero ι).destabilizer i).matrix = ((zero ι).destabilizer i).matrix * W)
    (hz : ∀ i, W * ((zero ι).stabilizer i).matrix = ((zero ι).stabilizer i).matrix * W) :
    W = W 0 0 • 1 := by
  have off (a c : ι → Bit) (h : a ≠ c) : W a c = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    have e := congrFun (congrFun (hz i) a) c
    rw [mul_matrix_apply, matrix_mul_apply] at e
    simp only [zero, add_zero, iPow_zero, one_mul, single_dotProduct] at e
    rcases bit_cases (a i) with ha | ha <;> rcases bit_cases (c i) with hc | hc
    · exact absurd (ha.trans hc.symm) hi
    · rw [ha, hc, sign_one, sign_zero, one_mul] at e
      linear_combination (-1 / 2 : ℂ) * e
    · rw [ha, hc, sign_one, sign_zero, mul_one] at e
      linear_combination (1 / 2 : ℂ) * e
    · exact absurd (ha.trans hc.symm) hi
  have move (c : ι → Bit) (i : ι) : W (c + Pi.single i 1) (c + Pi.single i 1) = W c c := by
    have e := congrFun (congrFun (hx i) (c + Pi.single i 1)) c
    rw [mul_matrix_apply, matrix_mul_apply] at e
    simp only [zero, iPow_zero, zero_dotProduct, sign_zero, mul_one, one_mul] at e
    rwa [add_assoc, bits_add_self, add_zero] at e
  have diag (c : ι → Bit) : W c c = W 0 0 := by
    have step (S : Finset ι) : W (∑ i ∈ S, Pi.single i (c i)) (∑ i ∈ S, Pi.single i (c i)) =
        W 0 0 := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih =>
        rw [Finset.sum_insert hi, add_comm]
        rcases bit_cases (c i) with h | h
        · rw [h, Pi.single_zero, add_zero, ih]
        · rw [h, move, ih]
    have h := step univ
    rwa [Finset.univ_sum_single] at h
  ext a c
  by_cases h : a = c
  · subst h
    simp [diag a]
  · simp [off a c h, h]

/-- **Clifford comparison.** Unitaries with equal conjugated images of every `X_i` and `Z_i`
differ by one unit scalar. -/
theorem unitary_unique {U V : Matrix (ι → Bit) (ι → Bit) ℂ} (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) (X Z : ι → Matrix (ι → Bit) (ι → Bit) ℂ)
    (ux : ∀ i, U * ((zero ι).destabilizer i).matrix = X i * U)
    (uz : ∀ i, U * ((zero ι).stabilizer i).matrix = Z i * U)
    (vx : ∀ i, V * ((zero ι).destabilizer i).matrix = X i * V)
    (vz : ∀ i, V * ((zero ι).stabilizer i).matrix = Z i * V) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ U = c • V := by
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  have pass (A R : Matrix (ι → Bit) (ι → Bit) ℂ) (u : U * A = R * U) (v : V * A = R * V) :
      (Vᴴ * U) * A = A * (Vᴴ * U) := by
    have e : Vᴴ * R = A * Vᴴ := by
      calc Vᴴ * R = Vᴴ * (R * V) * Vᴴ := by simp only [mul_assoc, hV', mul_one]
        _ = A * Vᴴ := by rw [← v, ← mul_assoc, hV, one_mul]
    rw [mul_assoc, u, ← mul_assoc, e, mul_assoc]
  have s := scalar_of_commute (Vᴴ * U) (fun i => pass _ _ (ux i) (vx i))
    fun i => pass _ _ (uz i) (vz i)
  set c := (Vᴴ * U) 0 0
  have hc : U = c • V := by
    calc U = V * (Vᴴ * U) := by rw [← mul_assoc, hV', one_mul]
      _ = c • V := by rw [s, Matrix.mul_smul, mul_one]
  refine ⟨c, ?_, hc⟩
  have n : star c * c = 1 := by
    have h := hU
    rw [hc, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hV, smul_smul] at h
    simpa using congrFun (congrFun h 0) 0
  have n' : ‖c‖ * ‖c‖ = 1 := by
    have := congrArg norm n
    simpa using this
  exact (mul_self_eq_one_iff.1 n').resolve_right (by linarith [norm_nonneg c])

end Tableau

end GeoZX.ZX
