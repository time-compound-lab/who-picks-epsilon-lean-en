import Mathlib

/-! Chapter 1  What "Arbitrarily Close" Means -/

namespace Ch01

-- 1.5 Unfolding Mathlib's Tendsto into ε-N form
open Filter Topology

example (a : ℕ → ℝ) (L : ℝ) :
    Tendsto a atTop (𝓝 L) ↔
      ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (a n) L < ε :=
  Metric.tendsto_atTop

-- 1.6 n / (n + 1) converges to 1
open Filter Topology

theorem n_div_succ :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (n + 1))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n + 1 := by positivity
  rw [Real.dist_eq]
  have key :
      (n : ℝ) / (n + 1) - 1 = -(1 / (n + 1)) := by
    field_simp
    ring
  rw [key, abs_neg, abs_of_pos (by positivity),
    div_lt_iff₀ hpos]
  rw [div_lt_iff₀ hε] at hN
  nlinarith

-- 1.7 Swapping the quantifiers
theorem swapped (a : ℕ → ℝ) (L : ℝ)
    (h : ∃ N, ∀ ε > 0, ∀ n ≥ N, |a n - L| < ε) :
    ∃ N, ∀ n ≥ N, a n = L := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn ↦ ?_⟩
  by_contra hne
  have hpos : 0 < |a n - L| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  have h' := hN |a n - L| hpos n hn
  exact lt_irrefl _ h'

-- 1.8 Continuity of functions is the same game
example (f : ℝ → ℝ) (a : ℝ) :
    ContinuousAt f a ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x,
        dist x a < δ → dist (f x) (f a) < ε :=
  Metric.continuousAt_iff

end Ch01
