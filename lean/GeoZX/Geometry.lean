/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-/
import GeoZX.PauliFlow
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Ideal real transport costs, from docs/specifications/geometry.md, quantitative.md and
geometric-strategies.md. Nothing here models binary64 arithmetic itself: enclosures take the
outward rounding inequalities as hypotheses.
-/

open Finset

namespace GeoZX.Geometry

section Cost

variable {E : Type*} [PseudoMetricSpace E]

/-- Sum of the lengths of all transport terms, parallel terms counted separately. -/
noncomputable def wireCost (terms : List (E × E)) : ℝ := (terms.map fun t => dist t.1 t.2).sum

/-- Costs add when lists of transport terms are joined. -/
theorem wireCost_append (a b : List (E × E)) : wireCost (a ++ b) = wireCost a + wireCost b := by
  simp [wireCost]

/-- Costs are never negative. -/
theorem wireCost_nonneg (a : List (E × E)) : 0 ≤ wireCost a := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
  exact dist_nonneg

/-- The order of the terms does not matter. -/
theorem wireCost_perm {a b : List (E × E)} (h : a.Perm b) : wireCost a = wireCost b :=
  (h.map _).sum_eq

/-- TransportDirect: removing the intermediate site `q` does not increase the cost. -/
theorem transport_direct (p q r : E) (rest : List (E × E)) :
    wireCost ((p, r) :: rest) ≤ wireCost ((p, q) :: (q, r) :: rest) := by
  have := dist_triangle p q r
  simp only [wireCost, List.map_cons, List.sum_cons]
  linarith

/-- TransportIdentity: a same-site term contributes zero. -/
theorem transport_identity (p : E) (rest : List (E × E)) :
    wireCost ((p, p) :: rest) = wireCost rest := by
  simp [wireCost]

/-- Isometric embeddings keep every cost. -/
theorem wireCost_isometry {F : Type*} [PseudoMetricSpace F] {f : E → F} (h : Isometry f)
    (a : List (E × E)) : wireCost (a.map fun t => (f t.1, f t.2)) = wireCost a := by
  simp [wireCost, Function.comp_def, h.dist_eq]

end Cost

/-- Append `k` zero coordinates. -/
noncomputable def appendZeros (n k : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + k)) :=
  WithLp.toLp 2 (Fin.append (fun i => v i) fun _ => 0)

/-- Appending zero coordinates keeps all distances. -/
theorem appendZeros_isometry (n k : ℕ) : Isometry (appendZeros n k) := by
  refine Isometry.of_dist_eq fun a b => ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_add]
  simp [appendZeros]

/-! ### Directed distance -/

/-- A complete exact map together with an ideal real cost. -/
structure Realization (T : Type*) where
  map : T
  cost : ℝ

open Classical in
/-- `max(C(after) - C(before), 0)` for equal maps, infinite otherwise. -/
noncomputable def directed {T : Type*} (a b : Realization T) : ENNReal :=
  if a.map = b.map then ENNReal.ofReal (b.cost - a.cost) else ⊤

/-- Reflexivity of the directed distance. -/
theorem directed_self {T : Type*} (a : Realization T) : directed a a = 0 := by
  simp [directed]

/-- The directed triangle inequality, including infinite distances. -/
theorem directed_triangle {T : Type*} (a b c : Realization T) :
    directed a c ≤ directed a b + directed b c := by
  unfold directed
  by_cases h : a.map = b.map
  · by_cases k : b.map = c.map
    · rw [ite_eq_left (h.trans k), ite_eq_left h, ite_eq_left k]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
      linarith
    · simp [k]
  · simp [h]

/-- Combine maps with any operation and add the costs, as unsimplified composition does. -/
def Realization.combine {T U W : Type*} (op : T → U → W) (a : Realization T)
    (b : Realization U) : Realization W := ⟨op a.map b.map, a.cost + b.cost⟩

/-- Composite distance is at most the sum of the component distances. -/
theorem directed_combine {T U W : Type*} (op : T → U → W) (a a' : Realization T)
    (b b' : Realization U) :
    directed (a.combine op b) (a'.combine op b') ≤ directed a a' + directed b b' := by
  unfold directed Realization.combine
  by_cases h : a.map = a'.map
  · by_cases k : b.map = b'.map
    · rw [ite_eq_left (by simp [h, k]), ite_eq_left h, ite_eq_left k]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
      linarith
    · simp [k]
  · simp [h]

/-- A common context keeps every finite distance. -/
theorem directed_context {T U W : Type*} (op : T → U → W) (a a' : Realization T)
    (b : Realization U) (h : a.map = a'.map) :
    directed (a.combine op b) (a'.combine op b) = directed a a' := by
  simp [directed, Realization.combine, h]

/-! ### Certified relocation -/

/-- Outward-rounded squares, sums and square roots enclose a Euclidean distance. -/
theorem distance_enclosed {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) (lo hi : Fin n → ℝ)
    {sumLo sumHi rootLo rootHi : ℝ} (nonneg : ∀ i, 0 ≤ lo i)
    (lower : ∀ i, lo i ≤ |a i - b i|) (upper : ∀ i, |a i - b i| ≤ hi i)
    (hsumLo : sumLo ≤ ∑ i, lo i ^ 2) (hsumHi : ∑ i, hi i ^ 2 ≤ sumHi)
    (hrootLo : rootLo ≤ √sumLo) (hrootHi : √sumHi ≤ rootHi) :
    rootLo ≤ dist a b ∧ dist a b ≤ rootHi := by
  rw [EuclideanSpace.dist_eq]
  constructor
  · refine hrootLo.trans (Real.sqrt_le_sqrt (hsumLo.trans (Finset.sum_le_sum fun i _ => ?_)))
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (nonneg i) (lower i) 2
  · refine le_trans (Real.sqrt_le_sqrt (le_trans (Finset.sum_le_sum fun i _ => ?_) hsumHi)) hrootHi
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (upper i) 2

/-- Disjoint cost intervals of the changed terms certify a strict decrease of the complete
cost, whatever the unchanged terms are. -/
theorem relocation_decreases {E : Type*} [PseudoMetricSpace E]
    {unchanged before after : List (E × E)} {lower upper : ℝ}
    (h : lower ≤ wireCost before) (k : wireCost after ≤ upper) (disjoint : upper < lower) :
    wireCost (unchanged ++ after) < wireCost (unchanged ++ before) := by
  rw [wireCost_append, wireCost_append]
  linarith

end GeoZX.Geometry
