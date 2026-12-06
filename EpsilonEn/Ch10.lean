import Mathlib

/-! Chapter 10  The Extreme Value Theorem -/

namespace Ch10

-- 10.2 No maximum on an open interval
example : ¬ ∃ c ∈ Set.Ioo (0 : ℝ) 1,
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ≤ c := by
  rintro ⟨c, ⟨hc0, hc1⟩, h⟩
  have := h ((c + 1) / 2) ⟨by linarith, by linarith⟩
  linarith

-- 10.6 Limits of points in a closed interval stay in it
theorem closed_limit (x : ℕ → ℝ) (a b L : ℝ)
    (hx : ∀ n, a ≤ x n ∧ x n ≤ b)
    (hL : ∀ ε > 0, ∃ N, ∀ n ≥ N, |x n - L| < ε) :
    a ≤ L ∧ L ≤ b := by
  constructor
  · by_contra h
    push Not at h
    obtain ⟨N, hN⟩ := hL (a - L) (by linarith)
    have h' := hN N le_rfl
    rw [abs_lt] at h'
    linarith [(hx N).1]
  · by_contra h
    push Not at h
    obtain ⟨N, hN⟩ := hL (L - b) (by linarith)
    have h' := hN N le_rfl
    rw [abs_lt] at h'
    linarith [(hx N).2]

-- 10.7 The extreme value theorem
theorem max_on_Icc (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ c ∈ Set.Icc a b,
      ∀ x ∈ Set.Icc a b, f x ≤ f c := by
  obtain ⟨c, hc, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr hab) hf
  exact ⟨c, hc, fun x hx ↦ hmax hx⟩

end Ch10
