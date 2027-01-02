/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.ZMod.Basic

/-!
Complex tensor semantics of graph-like diagrams, from docs/specifications/semantics.md.

A phase `α : ℝ` denotes the angle `π α`. `Diagram.tensor` contracts one independent bit
per edge end, exactly as the defining tensor network does. Boundary attachments are Plain
edges, that is identity contractions, so a boundary bit is directly a spider leg.
-/

open Finset

namespace GeoZX.ZX

/-- A computational basis bit; addition is exclusive or. -/
abbrev Bit := ZMod 2

/-- `exp(iπα)` when the bit is one, and one when it is zero. -/
noncomputable def phaseFactor (α : ℝ) (b : Bit) : ℂ :=
  if b = 0 then 1 else Complex.exp (Real.pi * α * Complex.I)

/-- Normalized Hadamard entry `(-1)^(a*b) / sqrt(2)`. -/
noncomputable def hadamard (a b : Bit) : ℂ :=
  (-1) ^ (a.val * b.val) / (Real.sqrt 2 : ℂ)

/-- Z-spider entry: one if all legs are zero, plus `exp(iπα)` if all legs are one.
With no legs both conditions hold, giving `1 + exp(iπα)`. -/
noncomputable def zSpider {ι : Type*} [Fintype ι] (α : ℝ) (legs : ι → Bit) : ℂ :=
  (if ∀ i, legs i = 0 then 1 else 0) +
    (if ∀ i, legs i = 1 then Complex.exp (Real.pi * α * Complex.I) else 0)

theorem sum_bit (f : Bit → ℂ) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f

/-- A Z spider is a sum over one bit that all legs must equal. -/
theorem zSpider_eq_sum {ι : Type*} [Fintype ι] (α : ℝ) (legs : ι → Bit) :
    zSpider α legs = ∑ b, phaseFactor α b * ∏ i, if legs i = b then (1 : ℂ) else 0 := by
  rw [sum_bit]
  simp [zSpider, phaseFactor, Fintype.prod_boole]

theorem hadamard_symm (a b : Bit) : hadamard a b = hadamard b a := by
  simp [hadamard, Nat.mul_comm]

/-- Phases are used modulo two. -/
theorem phaseFactor_add_two_mul (α : ℝ) (n : ℤ) (b : Bit) :
    phaseFactor (α + 2 * n) b = phaseFactor α b := by
  unfold phaseFactor
  split_ifs
  · rfl
  · rw [← Complex.exp_periodic.int_mul n (Real.pi * α * Complex.I)]
    congr 1
    push_cast
    ring

/-- Phase factors multiply by adding phases. -/
theorem phaseFactor_mul (α β : ℝ) (b : Bit) :
    phaseFactor α b * phaseFactor β b = phaseFactor (α + β) b := by
  unfold phaseFactor
  split_ifs
  · simp
  · rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem phaseFactor_zero (b : Bit) : phaseFactor 0 b = 1 := by
  simp [phaseFactor]

/-- A graph-like diagram: Z spiders, simple normalized Hadamard edges, Plain ordered
boundary attachments with `m` outputs and `n` inputs, and a complex scalar. -/
structure Diagram (V : Type*) (m n : ℕ) where
  graph : SimpleGraph V
  phase : V → ℝ
  output : Fin m → V
  input : Fin n → V
  scalar : ℂ

noncomputable local instance adjDecidable {V : Type*} (G : SimpleGraph V) :
    DecidableRel G.Adj := Classical.decRel _

namespace Diagram

-- One equality decision for vertices and nested subtypes, taken from their order.
attribute [local instance 2000] LinearOrder.toDecidableEq

variable {V : Type*} [Fintype V] [LinearOrder V] {m n : ℕ}

/-- One bit for each end of each internal edge. -/
abbrev EdgeEnds (D : Diagram V m n) := (v : V) → {w // D.graph.Adj v w} → Bit

/-- All legs of a spider: internal edge ends, then outputs, then inputs. -/
def legs (D : Diagram V m n) (x : Fin m → Bit) (y : Fin n → Bit) (d : D.EdgeEnds) (v : V) :
    {w // D.graph.Adj v w} ⊕ {i // D.output i = v} ⊕ {i // D.input i = v} → Bit :=
  Sum.elim (d v) (Sum.elim (fun i => x i) (fun i => y i))

/-- The matrix entry with ordered output bits `x` and input bits `y`: the full sum over
edge ends of all spider tensors and one normalized H per unordered edge. -/
noncomputable def tensor (D : Diagram V m n) (x : Fin m → Bit) (y : Fin n → Bit) : ℂ :=
  D.scalar * ∑ d : D.EdgeEnds, (∏ v, zSpider (D.phase v) (D.legs x y d v)) *
    ∏ e : {p : V × V // p.1 < p.2 ∧ D.graph.Adj p.1 p.2},
      hadamard (d e.1.1 ⟨e.1.2, e.2.2⟩) (d e.1.2 ⟨e.1.1, e.2.2.symm⟩)

/-- Hadamard factor between two spider bits; one for a nonadjacent pair. -/
noncomputable def link (D : Diagram V m n) (b : V → Bit) (u v : V) : ℂ :=
  if D.graph.Adj u v then hadamard (b u) (b v) else 1

/-- Summand when every spider carries one bit. -/
noncomputable def term (D : Diagram V m n) (x : Fin m → Bit) (y : Fin n → Bit)
    (b : V → Bit) : ℂ :=
  (∏ v, phaseFactor (D.phase v) (b v)) *
    (∏ u, ∏ v, if u < v then D.link b u v else 1) *
    ((∏ i, if x i = b (D.output i) then (1 : ℂ) else 0) *
      ∏ i, if y i = b (D.input i) then (1 : ℂ) else 0)

/-- Contracting all edge ends is the same as summing one bit per spider. -/
theorem tensor_eq_sum_term (D : Diagram V m n) (x : Fin m → Bit) (y : Fin n → Bit) :
    D.tensor x y = D.scalar * ∑ b : V → Bit, D.term x y b := by
  unfold tensor
  congr 1
  simp_rw [zSpider_eq_sum, Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have legsProd (d : D.EdgeEnds) :
      (∏ v, ∏ i, if D.legs x y d v i = b v then (1 : ℂ) else 0) =
        (if d = (fun v _ => b v) then 1 else 0) *
          ((∏ i, if x i = b (D.output i) then (1 : ℂ) else 0) *
            ∏ i, if y i = b (D.input i) then (1 : ℂ) else 0) := by
    simp_rw [Fintype.prod_sum_type, Finset.prod_mul_distrib]
    congr 1
    · simp only [legs, Sum.elim_inl, funext_iff]
      by_cases h : ∀ v w, d v w = b v
      · simp [h]
      · rw [ite_eq_right h]
        push Not at h
        obtain ⟨v, w, hw⟩ := h
        exact Finset.prod_eq_zero (mem_univ v)
          (Finset.prod_eq_zero (mem_univ w) (ite_eq_right hw))
    · congr 1
      · rw [← Fintype.prod_fiberwise D.output]
        refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun i _ => ?_
        simp [legs, i.2]
        congr
      · rw [← Fintype.prod_fiberwise D.input]
        refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun i _ => ?_
        simp [legs, i.2]
        congr
  have edges :
      (∏ e : {p : V × V // p.1 < p.2 ∧ D.graph.Adj p.1 p.2},
        hadamard (b e.1.1) (b e.1.2)) =
        ∏ u, ∏ v, if u < v then D.link b u v else 1 := by
    rw [← Fintype.prod_prod_type' (f := fun u v => if u < v then D.link b u v else 1),
      ← Finset.prod_subtype (univ.filter fun p : V × V => p.1 < p.2 ∧ D.graph.Adj p.1 p.2)
        (by simp) (fun p : V × V => hadamard (b p.1) (b p.2)), Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases h : p.1 < p.2 <;> simp [h, link]
  simp_rw [Finset.prod_mul_distrib, legsProd]
  rw [Finset.sum_eq_single (fun v _ => b v)]
  · simp only [ite_true, one_mul, term, ← edges]
    ring
  · intro d _ h
    simp [h]
  · simp

end Diagram
end GeoZX.ZX
