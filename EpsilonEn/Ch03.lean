import Mathlib

/-! Chapter 3  Sums of Convergent Sequences -/

namespace Ch03

-- 3.6 The limit of a sum
theorem seq_add (a b : ℕ → ℝ) (A B : ℝ)
    (ha : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - A| < ε)
    (hb : ∀ ε > 0, ∃ N, ∀ n ≥ N, |b n - B| < ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N,
      |(a n + b n) - (A + B)| < ε := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := ha (ε / 2) (by linarith)
  obtain ⟨N₂, h₂⟩ := hb (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have e₁ := h₁ n (le_of_max_le_left hn)
  have e₂ := h₂ n (le_of_max_le_right hn)
  calc |(a n + b n) - (A + B)|
      = |(a n - A) + (b n - B)| := by ring_nf
    _ ≤ |a n - A| + |b n - B| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

-- 3.7 A limit is unique
theorem limit_unique (a : ℕ → ℝ) (A B : ℝ)
    (hA : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - A| < ε)
    (hB : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - B| < ε) :
    A = B := by
  by_contra hne
  have hd : 0 < |A - B| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N₁, h₁⟩ := hA (|A - B| / 2) (by linarith)
  obtain ⟨N₂, h₂⟩ := hB (|A - B| / 2) (by linarith)
  set n := max N₁ N₂
  have e₁ := h₁ n (le_max_left _ _)
  have e₂ := h₂ n (le_max_right _ _)
  have tri : |A - B| ≤ |a n - A| + |a n - B| := by
    calc |A - B| = |(a n - B) - (a n - A)| := by
          ring_nf
      _ ≤ |a n - B| + |a n - A| := abs_sub _ _
      _ = |a n - A| + |a n - B| := add_comm _ _
  linarith

-- 3.8 Comparing with Mathlib
open Filter Topology

example (a b : ℕ → ℝ) (A B : ℝ)
    (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun n ↦ a n + b n) atTop (𝓝 (A + B)) :=
  ha.add hb

end Ch03
