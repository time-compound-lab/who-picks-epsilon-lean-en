import Mathlib

/-! Chapter 15  Euler's Formula -/

namespace Ch15

-- Opening scene: e^{iπ} + 1 = 0
open Complex

example : exp (Real.pi * I) + 1 = 0 := by
  rw [exp_mul_I]
  simp

-- 15.2 Euler's formula
open Complex

example (θ : ℝ) :
    exp (θ * I) = Real.cos θ + Real.sin θ * I := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]

-- 15.3 Mathlib defines cos by exp
open Complex

example (z : ℂ) :
    cos z = (exp (z * I) + exp (-z * I)) / 2 := rfl

-- 15.5 e^{iθ} lies on the unit circle
open Complex

example (θ : ℝ) : ‖exp (θ * I)‖ = 1 :=
  norm_exp_ofReal_mul_I θ

example (θ : ℝ) :
    Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq θ

-- 15.6 e^{iθ} turns at speed 1
open Complex

theorem euler_deriv (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exp (t * I))
      (I * exp (θ * I)) θ := by
  have h :
      HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) I θ := by
    simpa using
      (hasDerivAt_id (θ : ℝ)).ofReal_comp.mul_const I
  have := h.cexp
  simpa [mul_comm] using this

example (θ : ℝ) : ‖I * exp (θ * I)‖ = 1 := by
  rw [norm_mul, norm_I, norm_exp_ofReal_mul_I,
    one_mul]

-- 15.7 π and cos
example : Real.cos (Real.pi / 2) = 0 :=
  Real.cos_pi_div_two

example (θ : ℝ) :
    Real.cos (θ + 2 * Real.pi) = Real.cos θ :=
  Real.cos_add_two_pi θ

end Ch15
