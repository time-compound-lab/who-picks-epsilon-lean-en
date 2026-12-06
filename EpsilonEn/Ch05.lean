import Mathlib

/-! Chapter 5  x² Is Continuous -/

namespace Ch05

-- 5.6 x² is continuous at every point
theorem sq_continuous (a : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ x,
      |x - a| < δ → |x ^ 2 - a ^ 2| < ε := by
  intro ε hε
  have hK : 0 < 2 * |a| + 1 := by positivity
  refine ⟨min 1 (ε / (2 * |a| + 1)),
    lt_min one_pos (by positivity), fun x hx ↦ ?_⟩
  have hx₁ : |x - a| < 1 :=
    lt_of_lt_of_le hx (min_le_left _ _)
  have hx₂ : |x - a| < ε / (2 * |a| + 1) :=
    lt_of_lt_of_le hx (min_le_right _ _)
  have hsum : |x + a| ≤ 2 * |a| + 1 := by
    calc |x + a| = |(x - a) + 2 * a| := by ring_nf
      _ ≤ |x - a| + |2 * a| := abs_add_le _ _
      _ = |x - a| + 2 * |a| := by
          rw [abs_mul, abs_two]
      _ ≤ 2 * |a| + 1 := by linarith
  calc |x ^ 2 - a ^ 2| = |x - a| * |x + a| := by
        rw [← abs_mul]
        ring_nf
    _ ≤ |x - a| * (2 * |a| + 1) := by
        gcongr
    _ < ε / (2 * |a| + 1) * (2 * |a| + 1) := by
        gcongr
    _ = ε := by field_simp

-- 5.7 Comparing with Mathlib
example : Continuous (fun x : ℝ ↦ x ^ 2) := by
  fun_prop

end Ch05
