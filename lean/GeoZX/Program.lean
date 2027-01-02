/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-/
import GeoZX.Cyclotomic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
Gate and Program algebra, from docs/specifications/phase-gadgets.md and circuits.md.

Programs of any width denote complex matrices indexed by ordered bit tuples: outputs are
rows, inputs are columns and wire zero is the first, most significant bit.
-/

open Finset Matrix
open scoped Kronecker

namespace GeoZX.ZX

/-! ### One-qubit matrices -/

noncomputable def hMatrix : Matrix Bit Bit ℂ := Matrix.of hadamard

/-- `diag(1, exp(iπα))`. -/
noncomputable def zMatrix (α : ℝ) : Matrix Bit Bit ℂ := Matrix.diagonal (phaseFactor α)

/-- `H diag(1, exp(iπα)) H`, with no discarded global phase. -/
noncomputable def xMatrix (α : ℝ) : Matrix Bit Bit ℂ := hMatrix * zMatrix α * hMatrix

theorem hMatrix_adjoint : hMatrixᴴ = hMatrix := by
  ext a b
  simp [hMatrix, hadamard, Matrix.conjTranspose_apply, Nat.mul_comm]

theorem hMatrix_mul_self : hMatrix * hMatrix = 1 := by
  have h2 := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  ext a b
  rw [Matrix.mul_apply, sum_bit]
  simp only [hMatrix, Matrix.of_apply, hadamard_symm a]
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [hadamard_zero_left, hadamard_one_left] <;> field_simp <;>
    first | ring1 | linear_combination -h2

theorem star_phaseFactor (α : ℝ) (b : Bit) : star (phaseFactor α b) = phaseFactor (-α) b := by
  unfold phaseFactor
  split_ifs
  · simp
  · rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp

theorem zMatrix_adjoint (α : ℝ) : (zMatrix α)ᴴ = zMatrix (-α) := by
  rw [zMatrix, Matrix.diagonal_conjTranspose]
  congr 1
  exact funext (star_phaseFactor α)

theorem zMatrix_mul (α β : ℝ) : zMatrix α * zMatrix β = zMatrix (α + β) := by
  simp [zMatrix, Matrix.diagonal_mul_diagonal, phaseFactor_mul]

theorem zMatrix_zero : zMatrix 0 = 1 := by
  rw [zMatrix, funext phaseFactor_zero]
  exact Matrix.diagonal_one

theorem xMatrix_adjoint (α : ℝ) : (xMatrix α)ᴴ = xMatrix (-α) := by
  simp only [xMatrix, Matrix.conjTranspose_mul, hMatrix_adjoint, zMatrix_adjoint, mul_assoc]

theorem xMatrix_mul (α β : ℝ) : xMatrix α * xMatrix β = xMatrix (α + β) := by
  calc xMatrix α * xMatrix β
      = hMatrix * zMatrix α * (hMatrix * hMatrix) * zMatrix β * hMatrix := by
        simp only [xMatrix, mul_assoc]
    _ = xMatrix (α + β) := by
        rw [hMatrix_mul_self, mul_one, mul_assoc hMatrix, zMatrix_mul, xMatrix]

theorem xMatrix_zero : xMatrix 0 = 1 := by
  simp [xMatrix, zMatrix_zero, hMatrix_mul_self]

/-! ### Embedding on wires -/

/-- Act by `u` on wire `q` and by the identity on every other wire. -/
def onWire {n : ℕ} (q : Fin n) (u : Matrix Bit Bit ℂ) :
    Matrix (Fin n → Bit) (Fin n → Bit) ℂ :=
  (u ⊗ₖ (1 : Matrix ({j // j ≠ q} → Bit) ({j // j ≠ q} → Bit) ℂ)).submatrix
    (Equiv.funSplitAt q Bit) (Equiv.funSplitAt q Bit)

theorem onWire_apply {n : ℕ} (q : Fin n) (u : Matrix Bit Bit ℂ) (r c : Fin n → Bit) :
    onWire q u r c = if ∀ j, j ≠ q → r j = c j then u (r q) (c q) else 0 := by
  simp [onWire, Matrix.one_apply, funext_iff, Equiv.funSplitAt, Equiv.piSplitAt]

theorem onWire_mul {n : ℕ} (q : Fin n) (u v : Matrix Bit Bit ℂ) :
    onWire q u * onWire q v = onWire q (u * v) := by
  rw [onWire, onWire, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul, onWire]

theorem onWire_one {n : ℕ} (q : Fin n) : onWire q 1 = 1 := by
  rw [onWire, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem onWire_adjoint {n : ℕ} (q : Fin n) (u : Matrix Bit Bit ℂ) :
    (onWire q u)ᴴ = onWire q uᴴ := by
  rw [onWire, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, onWire]

/-- Exclusive or of the control bit into the target bit. -/
def cnotMap {n : ℕ} (c t : Fin n) (b : Fin n → Bit) : Fin n → Bit :=
  Function.update b t (b t + b c)

theorem cnotMap_involutive {n : ℕ} {c t : Fin n} (h : c ≠ t) (b : Fin n → Bit) :
    cnotMap c t (cnotMap c t b) = b := by
  have two : ∀ x y : Bit, x + y + y = x := by decide
  simp [cnotMap, h, two]

/-- The computational-basis permutation matrix of CNOT. -/
def cnotMatrix {n : ℕ} (c t : Fin n) : Matrix (Fin n → Bit) (Fin n → Bit) ℂ :=
  Matrix.of fun r b => if r = cnotMap c t b then 1 else 0

theorem cnotMatrix_adjoint {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    (cnotMatrix c t)ᴴ = cnotMatrix c t := by
  ext r b
  have e : b = cnotMap c t r ↔ r = cnotMap c t b :=
    ⟨fun e => by rw [e, cnotMap_involutive h], fun e => by rw [e, cnotMap_involutive h]⟩
  simp [cnotMatrix, Matrix.conjTranspose_apply, e, apply_ite]

theorem cnotMatrix_mul_self {n : ℕ} {c t : Fin n} (h : c ≠ t) :
    cnotMatrix c t * cnotMatrix c t = 1 := by
  ext r b
  simp [cnotMatrix, Matrix.mul_apply, Matrix.one_apply, cnotMap_involutive h]

/-! ### Gates -/

/-- Validated gates on `n` wires; a CNOT has distinct operands. -/
inductive Gate (n : ℕ) where
  | h (q : Fin n)
  | zPhase (q : Fin n) (α : ℝ)
  | xPhase (q : Fin n) (α : ℝ)
  | cnot (c t : Fin n) (distinct : c ≠ t)

namespace Gate

noncomputable def matrix {n : ℕ} : Gate n → Matrix (Fin n → Bit) (Fin n → Bit) ℂ
  | h q => onWire q hMatrix
  | zPhase q α => onWire q (zMatrix α)
  | xPhase q α => onWire q (xMatrix α)
  | cnot c t _ => cnotMatrix c t

/-- Negate phase angles; H and CNOT are unchanged. -/
def adjoint {n : ℕ} : Gate n → Gate n
  | zPhase q α => zPhase q (-α)
  | xPhase q α => xPhase q (-α)
  | g => g

/-- Relabel wires injectively. -/
def map {m n : ℕ} (e : Fin m ↪ Fin n) : Gate m → Gate n
  | h q => h (e q)
  | zPhase q α => zPhase (e q) α
  | xPhase q α => xPhase (e q) α
  | cnot c t d => cnot (e c) (e t) (e.injective.ne d)

/-- The adjoint of a gate is an involution. -/
theorem adjoint_adjoint {n : ℕ} (g : Gate n) : g.adjoint.adjoint = g := by
  cases g <;> simp [adjoint]

/-- The adjoint of a gate denotes the conjugate transpose. -/
theorem adjoint_matrix {n : ℕ} (g : Gate n) : g.adjoint.matrix = g.matrixᴴ := by
  cases g with
  | h q => simp [adjoint, matrix, onWire_adjoint, hMatrix_adjoint]
  | zPhase q α => simp [adjoint, matrix, onWire_adjoint, zMatrix_adjoint]
  | xPhase q α => simp [adjoint, matrix, onWire_adjoint, xMatrix_adjoint]
  | cnot c t d => simp [adjoint, matrix, cnotMatrix_adjoint d]

/-- Every gate is unitary, so its adjoint is its inverse. -/
theorem adjoint_mul_self {n : ℕ} (g : Gate n) : g.matrixᴴ * g.matrix = 1 := by
  rw [← adjoint_matrix]
  cases g with
  | h q => simp [adjoint, matrix, onWire_mul, hMatrix_mul_self, onWire_one]
  | zPhase q α => simp [adjoint, matrix, onWire_mul, zMatrix_mul, zMatrix_zero, onWire_one]
  | xPhase q α => simp [adjoint, matrix, onWire_mul, xMatrix_mul, xMatrix_zero, onWire_one]
  | cnot c t d => simp [adjoint, matrix, cnotMatrix_mul_self d]

/-- Stored phases matter only modulo two. -/
theorem phase_matrix_periodic {n : ℕ} (q : Fin n) (α : ℝ) (k : ℤ) :
    (zPhase q (α + 2 * k)).matrix = (zPhase q α).matrix ∧
      (xPhase q (α + 2 * k)).matrix = (xPhase q α).matrix := by
  have h : zMatrix (α + 2 * k) = zMatrix α := by
    unfold zMatrix
    congr 1
    exact funext (phaseFactor_add_two_mul α k)
  simp [matrix, xMatrix, h]

end Gate

/-! ### Tensor product of wire groups -/

/-- Split `m + n` ordered bits into the first `m` and the last `n`. -/
def splitBits (m n : ℕ) : (Fin (m + n) → Bit) ≃ (Fin m → Bit) × (Fin n → Bit) where
  toFun b := (fun i => b (Fin.castAdd n i), fun j => b (Fin.natAdd m j))
  invFun p := Fin.append p.1 p.2
  left_inv b := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
  right_inv p := by simp

/-- Kronecker product with the left factor on the more significant wires. -/
def wireTensor {m n : ℕ} (A : Matrix (Fin m → Bit) (Fin m → Bit) ℂ)
    (B : Matrix (Fin n → Bit) (Fin n → Bit) ℂ) :
    Matrix (Fin (m + n) → Bit) (Fin (m + n) → Bit) ℂ :=
  (A ⊗ₖ B).submatrix (splitBits m n) (splitBits m n)

theorem wireTensor_mul {m n : ℕ} (A C : Matrix (Fin m → Bit) (Fin m → Bit) ℂ)
    (B D : Matrix (Fin n → Bit) (Fin n → Bit) ℂ) :
    wireTensor A B * wireTensor C D = wireTensor (A * C) (B * D) := by
  rw [wireTensor, wireTensor, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, wireTensor]

theorem wireTensor_one {m n : ℕ} :
    wireTensor (1 : Matrix (Fin m → Bit) (Fin m → Bit) ℂ)
      (1 : Matrix (Fin n → Bit) (Fin n → Bit) ℂ) = 1 := by
  rw [wireTensor, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem wireTensor_adjoint {m n : ℕ} (A : Matrix (Fin m → Bit) (Fin m → Bit) ℂ)
    (B : Matrix (Fin n → Bit) (Fin n → Bit) ℂ) :
    (wireTensor A B)ᴴ = wireTensor Aᴴ Bᴴ := by
  rw [wireTensor, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, wireTensor]

/-- A gate on the leading wires is the left Kronecker factor. -/
theorem Gate.matrix_castAdd {m : ℕ} (n : ℕ) (g : Gate m) :
    (g.map (Fin.castAddEmb n)).matrix = wireTensor g.matrix 1 := by
  have one (q : Fin m) (u : Matrix Bit Bit ℂ) :
      onWire (Fin.castAdd n q) u = wireTensor (onWire q u) 1 := by
    ext r c
    simp only [wireTensor, splitBits, Matrix.submatrix_apply, Equiv.coe_fn_mk,
      Matrix.kroneckerMap_apply, onWire_apply, Matrix.one_apply, funext_iff, Fin.forall_fin_add]
    have ne (j : Fin n) : Fin.natAdd m j ≠ Fin.castAdd n q := by
      intro e; have := congrArg Fin.val e; simp at this; omega
    simp only [ne, ne_eq, not_false_eq_true, true_implies, Fin.castAdd_inj, ite_and, mul_ite,
      mul_one, mul_zero]
    split_ifs <;> rfl
  cases g with
  | h q => exact one q _
  | zPhase q α => exact one q _
  | xPhase q α => exact one q _
  | cnot c t d =>
    ext r b
    have ne (j : Fin n) : Fin.natAdd m j ≠ Fin.castAdd n t := by
      intro e; have := congrArg Fin.val e; simp at this; omega
    simp only [Gate.map, Gate.matrix, cnotMatrix, wireTensor, splitBits, Matrix.submatrix_apply,
      Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, funext_iff,
      Fin.forall_fin_add, cnotMap, Function.update_apply, Fin.castAddEmb_apply, Fin.castAdd_inj,
      ne, ite_false, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl

/-- A gate on the trailing wires is the right Kronecker factor. -/
theorem Gate.matrix_natAdd (m : ℕ) {n : ℕ} (g : Gate n) :
    (g.map (Fin.natAddEmb m)).matrix = wireTensor 1 g.matrix := by
  have one (q : Fin n) (u : Matrix Bit Bit ℂ) :
      onWire (Fin.natAdd m q) u = wireTensor 1 (onWire q u) := by
    ext r c
    simp only [wireTensor, splitBits, Matrix.submatrix_apply, Equiv.coe_fn_mk,
      Matrix.kroneckerMap_apply, onWire_apply, Matrix.one_apply, funext_iff, Fin.forall_fin_add]
    have ne (j : Fin m) : Fin.castAdd n j ≠ Fin.natAdd m q := by
      intro e; have := congrArg Fin.val e; simp at this; omega
    simp only [ne, ne_eq, not_false_eq_true, true_implies, Fin.natAdd_inj, ite_and, ite_mul,
      one_mul, zero_mul]
  cases g with
  | h q => exact one q _
  | zPhase q α => exact one q _
  | xPhase q α => exact one q _
  | cnot c t d =>
    ext r b
    have ne (j : Fin m) : Fin.castAdd n j ≠ Fin.natAdd m t := by
      intro e; have := congrArg Fin.val e; simp at this; omega
    simp only [Gate.map, Gate.matrix, cnotMatrix, wireTensor, splitBits, Matrix.submatrix_apply,
      Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, funext_iff,
      Fin.forall_fin_add, cnotMap, Function.update_apply, Fin.natAddEmb_apply, Fin.natAdd_inj,
      ne, ite_false, ite_and, ite_mul, one_mul, zero_mul]

/-! ### Programs -/

/-- Gates in application order with one complete complex multiplier. -/
@[ext]
structure Program (n : ℕ) where
  gates : List (Gate n)
  scalar : ℂ

/-- The first gate in the list acts first, hence is the rightmost factor. -/
noncomputable def gatesMatrix {n : ℕ} : List (Gate n) → Matrix (Fin n → Bit) (Fin n → Bit) ℂ
  | [] => 1
  | g :: gs => gatesMatrix gs * g.matrix

theorem gatesMatrix_append {n : ℕ} (a b : List (Gate n)) :
    gatesMatrix (a ++ b) = gatesMatrix b * gatesMatrix a := by
  induction a with
  | nil => simp [gatesMatrix]
  | cons g a ih => simp [gatesMatrix, ih, mul_assoc]

theorem gatesMatrix_adjoint {n : ℕ} (a : List (Gate n)) :
    gatesMatrix (a.reverse.map Gate.adjoint) = (gatesMatrix a)ᴴ := by
  induction a with
  | nil => simp [gatesMatrix]
  | cons g a ih =>
    rw [List.reverse_cons, List.map_append, gatesMatrix_append, ih]
    simp [gatesMatrix, Gate.adjoint_matrix, Matrix.conjTranspose_mul]

theorem gatesMatrix_unitary {n : ℕ} (a : List (Gate n)) :
    (gatesMatrix a)ᴴ * gatesMatrix a = 1 := by
  induction a with
  | nil => simp [gatesMatrix]
  | cons g a ih =>
    rw [gatesMatrix, Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc _ (gatesMatrix a), ih,
      one_mul, g.adjoint_mul_self]

namespace Program

noncomputable def matrix {n : ℕ} (p : Program n) : Matrix (Fin n → Bit) (Fin n → Bit) ℂ :=
  p.scalar • gatesMatrix p.gates

/-- Reverse the gates, take gate adjoints and conjugate the scalar. -/
noncomputable def adjoint {n : ℕ} (p : Program n) : Program n where
  gates := p.gates.reverse.map Gate.adjoint
  scalar := star p.scalar

/-- Apply `b` first, then `a`. -/
noncomputable def compose {n : ℕ} (a b : Program n) : Program n where
  gates := b.gates ++ a.gates
  scalar := a.scalar * b.scalar

/-- `a` on the more significant wires; every operand of `b` shifted by the width of `a`. -/
noncomputable def tensor {m n : ℕ} (a : Program m) (b : Program n) : Program (m + n) where
  gates := a.gates.map (Gate.map (Fin.castAddEmb n)) ++ b.gates.map (Gate.map (Fin.natAddEmb m))
  scalar := a.scalar * b.scalar

/-- The adjoint of a program denotes the conjugate transpose, scalar included. -/
theorem adjoint_matrix {n : ℕ} (p : Program n) : p.adjoint.matrix = p.matrixᴴ := by
  rw [matrix, matrix, adjoint, gatesMatrix_adjoint, Matrix.conjTranspose_smul]

/-- The adjoint of a program is an involution. -/
theorem adjoint_adjoint {n : ℕ} (p : Program n) : p.adjoint.adjoint = p := by
  ext1
  · simp [adjoint, List.map_reverse, Function.comp_def, Gate.adjoint_adjoint]
  · simp [adjoint]

/-- Composition denotes the matrix product, so `b` acts first. -/
theorem compose_matrix {n : ℕ} (a b : Program n) :
    (a.compose b).matrix = a.matrix * b.matrix := by
  simp [matrix, compose, gatesMatrix_append, smul_smul, mul_comm]

/-- Adjoint reverses composition, already as programs. -/
theorem adjoint_compose {n : ℕ} (a b : Program n) :
    (a.compose b).adjoint = b.adjoint.compose a.adjoint := by
  ext1
  · simp [adjoint, compose]
  · simp [adjoint, compose, mul_comm]

/-- The tensor product denotes the Kronecker product with `a` on the leading wires. -/
theorem tensor_matrix {m n : ℕ} (a : Program m) (b : Program n) :
    (a.tensor b).matrix = wireTensor a.matrix b.matrix := by
  have left (l : List (Gate m)) :
      gatesMatrix (l.map (Gate.map (Fin.castAddEmb n))) = wireTensor (gatesMatrix l) 1 := by
    induction l with
    | nil => simp [gatesMatrix, wireTensor_one]
    | cons g l ih => simp [gatesMatrix, ih, Gate.matrix_castAdd, wireTensor_mul]
  have right (l : List (Gate n)) :
      gatesMatrix (l.map (Gate.map (Fin.natAddEmb m))) = wireTensor 1 (gatesMatrix l) := by
    induction l with
    | nil => simp [gatesMatrix, wireTensor_one]
    | cons g l ih => simp [gatesMatrix, ih, Gate.matrix_natAdd, wireTensor_mul]
  simp only [matrix, tensor, gatesMatrix_append, left, right, wireTensor_mul, one_mul, mul_one]
  ext r c
  simp [wireTensor]
  ring

/-- Adjoint preserves tensor-product order. The gate lists can differ. -/
theorem adjoint_tensor_matrix {m n : ℕ} (a : Program m) (b : Program n) :
    (a.tensor b).adjoint.matrix = (a.adjoint.tensor b.adjoint).matrix := by
  simp only [adjoint_matrix, tensor_matrix, wireTensor_adjoint]

/-- Adjoint after the program leaves the squared scalar norm. -/
theorem adjoint_compose_self {n : ℕ} (p : Program n) :
    (p.adjoint.compose p).matrix = (star p.scalar * p.scalar) • 1 := by
  rw [compose_matrix, adjoint_matrix]
  simp [matrix, smul_smul, gatesMatrix_unitary, mul_comm]

/-- The adjoint is an inverse exactly when the scalar has unit norm. -/
theorem adjoint_is_inverse_iff {n : ℕ} (p : Program n) :
    (p.adjoint.compose p).matrix = 1 ↔ ‖p.scalar‖ = 1 := by
  have hs : star p.scalar * p.scalar = ((‖p.scalar‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [adjoint_compose_self, hs]
  constructor
  · intro h
    have e := congrFun (congrFun h 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
    have e' : ‖p.scalar‖ ^ 2 = 1 := by exact_mod_cast e
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e'
  · intro h
    simp [h]

end Program

/-! ### Global factor -/

/-- The factored multiplier `sqrt(2)^p * exp(iπα)`. -/
noncomputable def factorValue (p : ℤ) (α : ℝ) : ℂ := (Real.sqrt 2 : ℂ) ^ p * phaseFactor α 1

/-- Factors multiply by adding powers of `sqrt(2)` and phases. -/
theorem factorValue_mul (p q : ℤ) (α β : ℝ) :
    factorValue p α * factorValue q β = factorValue (p + q) (α + β) := by
  rw [factorValue, factorValue, factorValue, zpow_add₀ sqrt_two_ne_zero, ← phaseFactor_mul]
  ring

/-- Conjugation keeps the real power and negates the phase. -/
theorem star_factorValue (p : ℤ) (α : ℝ) : star (factorValue p α) = factorValue p (-α) := by
  rw [factorValue, star_mul', star_phaseFactor, factorValue, star_zpow₀]
  simp

/-! ### Most-significant-bit index -/

/-- Row or column index of a bit tuple; wire zero has weight `2^(n-1)`. -/
def msbIndex {n : ℕ} (b : Fin n → Bit) : ℕ := ∑ i, (b i).val * 2 ^ (n - 1 - i.val)

theorem msbIndex_succ {n : ℕ} (b : Fin (n + 1) → Bit) :
    msbIndex b = 2 * msbIndex (fun i : Fin n => b i.castSucc) + (b (Fin.last n)).val := by
  rw [msbIndex, Fin.sum_univ_castSucc, msbIndex, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : n + 1 - 1 - i.castSucc.val = (n - 1 - i.val) + 1 := by
      have := i.isLt
      simp only [Fin.val_castSucc]
      omega
    rw [h, pow_succ]
    ring
  · simp

/-- The index of an `n`-bit tuple is below `2^n`. -/
theorem msbIndex_lt {n : ℕ} (b : Fin n → Bit) : msbIndex b < 2 ^ n := by
  induction n with
  | zero => simp [msbIndex]
  | succ n ih =>
    have h := ih fun i => b i.castSucc
    have h' := ZMod.val_lt (b (Fin.last n))
    rw [msbIndex_succ, pow_succ]
    omega

/-- Different bit tuples have different indices. -/
theorem msbIndex_injective (n : ℕ) : Function.Injective (msbIndex (n := n)) := by
  induction n with
  | zero => exact fun a b _ => Subsingleton.elim a b
  | succ n ih =>
    intro a b h
    rw [msbIndex_succ, msbIndex_succ] at h
    have ha := ZMod.val_lt (a (Fin.last n))
    have hb := ZMod.val_lt (b (Fin.last n))
    have h1 := ih (show msbIndex (fun i : Fin n => a i.castSucc) =
      msbIndex (fun i : Fin n => b i.castSucc) by omega)
    have h2 : a (Fin.last n) = b (Fin.last n) := ZMod.val_injective 2 (by omega)
    funext i
    exact Fin.lastCases h2 (fun i => congrFun h1 i) i

/-- The first wire group gives the high part of the index, as in a Kronecker product. -/
theorem msbIndex_split {m n : ℕ} (b : Fin (m + n) → Bit) :
    msbIndex b = msbIndex (splitBits m n b).1 * 2 ^ n + msbIndex (splitBits m n b).2 := by
  rw [msbIndex, Fin.sum_univ_add, msbIndex, msbIndex, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : m + n - 1 - (Fin.castAdd n i).val = (m - 1 - i.val) + n := by
      have := i.isLt
      simp only [Fin.val_castAdd]
      omega
    rw [h, pow_add, splitBits]
    simp only [Equiv.coe_fn_mk]
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h : m + n - 1 - (Fin.natAdd m j).val = n - 1 - j.val := by
      have := j.isLt
      simp only [Fin.val_natAdd]
      omega
    rw [h, splitBits]
    simp only [Equiv.coe_fn_mk]

/-! ### Spider construction of gates -/

/-- X-spider entry `2^(-degree/2) (1 + (-1)^parity exp(iπα))`. -/
noncomputable def xSpider {ι : Type*} [Fintype ι] (α : ℝ) (legs : ι → Bit) : ℂ :=
  (1 + (if ∑ i, legs i = 0 then 1 else -1) * Complex.exp (Real.pi * α * Complex.I)) /
    (Real.sqrt 2 : ℂ) ^ Fintype.card ι

/-- A two-legged X spider is `H ZPhase H`. -/
theorem xSpider_two (α : ℝ) (r c : Bit) : xSpider α ![r, c] = xMatrix α r c := by
  have h2 := sqrt_two_mul_self
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  simp only [xMatrix, zMatrix, hMatrix, Matrix.mul_apply, sum_bit,
    Matrix.of_apply, hadamard_symm r]
  rcases bit_cases r with rfl | rfl <;> rcases bit_cases c with rfl | rfl <;>
    simp [xSpider, hadamard_zero_left, hadamard_one_left, phaseFactor, h11] <;> ring

/-- Zero-phase Z control and X target, joined by a Plain edge with scalar `sqrt(2)`, give
exactly the CNOT permutation. -/
theorem cnot_spiders (rc rt c t : Bit) :
    (Real.sqrt 2 : ℂ) * ∑ s : Bit, zSpider 0 ![rc, c, s] * xSpider 0 ![rt, t, s] =
      if rc = c ∧ rt = t + c then 1 else 0 := by
  have h2 := sqrt_two_mul_self
  have h0 := sqrt_two_ne_zero
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  have key : (Real.sqrt 2 : ℂ) * ((1 + 1) / (Real.sqrt 2 : ℂ) ^ 3) = 1 := by
    field_simp
    linear_combination -h2
  rw [sum_bit]
  rcases bit_cases rc with rfl | rfl <;> rcases bit_cases rt with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;> rcases bit_cases t with rfl | rfl <;>
    simp [zSpider, xSpider, Fin.forall_fin_succ, Fin.sum_univ_three, h11, key]

end GeoZX.ZX
