/-
SPDX-License-Identifier: Apache-2.0
SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
-/
import GeoZX.PhaseGadget

/-!
Complex interpretation of the exact coefficients `(a0 + a1 ω + a2 ω² + a3 ω³) / 2^e` with
`ω = exp(iπ/4)`, from docs/specifications/semantics.md. Coefficients here are unbounded
integers; nothing is claimed about finite-width arithmetic or canonical reduction.
-/

namespace GeoZX.ZX

/-- The primitive eighth root `exp(iπ/4)`. -/
noncomputable def omega : ℂ := Complex.exp (Real.pi / 4 * Complex.I)

/-- The complex number denoted by four integer coefficients and a dyadic exponent. -/
noncomputable def cyclotomicValue (a : Fin 4 → ℤ) (e : ℕ) : ℂ :=
  (a 0 + a 1 * omega + a 2 * omega ^ 2 + a 3 * omega ^ 3) / 2 ^ e

/-- The fourth power of `omega` is -1. -/
theorem omega_pow_four : omega ^ 4 = -1 := by
  rw [omega, ← Complex.exp_natCast_mul, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

theorem omega_eq : omega = (Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * Complex.I := by
  have h : ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [omega, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

/-- `sqrt(2) = ω - ω³`, so every power in the gadget factor has exact coefficients. -/
theorem sqrt_two_eq : (Real.sqrt 2 : ℂ) = cyclotomicValue ![0, 1, 0, -1] 0 := by
  have h2 := sqrt_two_mul_self
  have hI := Complex.I_mul_I
  have h3 : omega ^ 3 = -(Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * Complex.I := by
    rw [omega_eq]
    generalize (Real.sqrt 2 : ℂ) = r at *
    generalize Complex.I = i at *
    linear_combination (r / 8 * (1 + i) ^ 3) * h2 + (r / 4 * (3 + i)) * hI
  simp only [cyclotomicValue, h3]
  rw [omega_eq]
  simp
  ring

/-- The inverse `1/sqrt(2)` has coefficients `(0,1,0,-1)` and exponent one. -/
theorem inv_sqrt_two_eq : (Real.sqrt 2 : ℂ)⁻¹ = cyclotomicValue ![0, 1, 0, -1] 1 := by
  have h := sqrt_two_eq
  have h0 := sqrt_two_ne_zero
  have h2 := sqrt_two_mul_self
  have e : cyclotomicValue ![0, 1, 0, -1] 1 = cyclotomicValue ![0, 1, 0, -1] 0 / 2 := by
    simp [cyclotomicValue]
  rw [e, ← h]
  field_simp
  linear_combination -h2

/-- Multiplication uses `ω⁴ = -1`. -/
theorem cyclotomicValue_mul (a b : Fin 4 → ℤ) (e f : ℕ) :
    cyclotomicValue a e * cyclotomicValue b f =
      cyclotomicValue ![a 0 * b 0 - a 1 * b 3 - a 2 * b 2 - a 3 * b 1,
        a 0 * b 1 + a 1 * b 0 - a 2 * b 3 - a 3 * b 2,
        a 0 * b 2 + a 1 * b 1 + a 2 * b 0 - a 3 * b 3,
        a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0] (e + f) := by
  have h := omega_pow_four
  unfold cyclotomicValue
  rw [div_mul_div_comm, ← pow_add]
  congr 1
  simp
  linear_combination ((a 1 * b 3 + a 2 * b 2 + a 3 * b 1 : ℂ) +
    (a 2 * b 3 + a 3 * b 2) * omega + a 3 * b 3 * omega ^ 2) * h

/-- A phase `q/4` evaluated at bit one is the power `ω^q`. -/
theorem phaseFactor_quarter (q : ℤ) : phaseFactor (q / 4) 1 = omega ^ q := by
  rw [phaseFactor, ite_eq_right one_ne_zero, omega, ← Complex.exp_intCast_mul]
  congr 1
  push_cast
  ring

end GeoZX.ZX
