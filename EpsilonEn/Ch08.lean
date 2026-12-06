import Mathlib

/-! Chapter 8  Cauchy Sequences Converge -/

namespace Ch08

-- 8.5 A Cauchy sequence is bounded
theorem cauchy_bounded (a : ℕ → ℝ)
    (hc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      |a m - a n| < ε) :
    ∃ M, ∀ n, |a n| ≤ M := by
  obtain ⟨N, hN⟩ := hc 1 one_pos
  refine ⟨|a N| + 1 + ∑ i ∈ Finset.range N, |a i|,
    fun n ↦ ?_⟩
  have hs : 0 ≤ ∑ i ∈ Finset.range N, |a i| := by
    positivity
  rcases lt_or_ge n N with h | h
  · have : |a n| ≤ ∑ i ∈ Finset.range N, |a i| :=
      Finset.single_le_sum
        (fun i _ ↦ abs_nonneg (a i))
        (Finset.mem_range.mpr h)
    linarith [abs_nonneg (a N)]
  · have h1 := hN n h N le_rfl
    have h2 : |a n| ≤ |a n - a N| + |a N| := by
      calc |a n| = |(a n - a N) + a N| := by ring_nf
        _ ≤ |a n - a N| + |a N| := abs_add_le _ _
    linarith

-- 8.6 If a subsequence converges, so does the whole
theorem cauchy_of_subseq (a : ℕ → ℝ) (L : ℝ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      |a m - a n| < ε)
    (hs : ∀ ε > 0, ∃ N, ∀ k ≥ N, |a (φ k) - L| < ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hc (ε / 2) (by linarith)
  obtain ⟨N₂, h₂⟩ := hs (ε / 2) (by linarith)
  refine ⟨N₁, fun n hn ↦ ?_⟩
  set k := max N₁ N₂
  have hk : N₁ ≤ φ k :=
    le_trans (le_max_left _ _) (hφ.id_le k)
  have e₁ := h₁ n hn (φ k) hk
  have e₂ := h₂ k (le_max_right _ _)
  calc |a n - L|
      = |(a n - a (φ k)) + (a (φ k) - L)| := by
        ring_nf
    _ ≤ |a n - a (φ k)| + |a (φ k) - L| :=
        abs_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

-- 8.7 Putting it together
open Filter Topology

theorem cauchy_converges (a : ℕ → ℝ)
    (hc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      |a m - a n| < ε) :
    ∃ L, ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε := by
  obtain ⟨M, hM⟩ := cauchy_bounded a hc
  obtain ⟨L, -, φ, hφ, hL⟩ :=
    tendsto_subseq_of_bounded
      (Metric.isBounded_Icc (-M) M)
      (fun n ↦ abs_le.mp (hM n))
  rw [Metric.tendsto_atTop] at hL
  refine ⟨L, cauchy_of_subseq a L φ hφ hc ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hL ε hε
  exact ⟨N, fun k hk ↦ by
    simpa [Real.dist_eq] using hN k hk⟩

-- 8.8 Comparing with Mathlib
open Filter Topology

example (a : ℕ → ℝ) (hc : CauchySeq a) :
    ∃ L, Tendsto a atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete hc

end Ch08
