import Mathlib

/-! Chapter 7  The Bolzano–Weierstrass Theorem -/

namespace Ch07

-- 7.5 Subsequence indices are at least k
theorem sub_index (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∀ k, k ≤ φ k := by
  intro k
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h : φ k < φ (k + 1) :=
      hφ (Nat.lt_succ_self k)
    omega

-- 7.6 Subsequences converge to the same limit
theorem subseq_tendsto (a : ℕ → ℝ) (L : ℝ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ha : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε) :
    ∀ ε > 0, ∃ N, ∀ k ≥ N, |a (φ k) - L| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  exact ⟨N, fun k hk ↦
    hN (φ k) (le_trans hk (sub_index φ hφ k))⟩

-- 7.7 Bolzano–Weierstrass in Mathlib
open Filter Topology

theorem bw (a : ℕ → ℝ) (M : ℝ) (h : ∀ n, |a n| ≤ M) :
    ∃ L, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (a ∘ φ) atTop (𝓝 L) := by
  obtain ⟨L, -, φ, hφ, hL⟩ :=
    tendsto_subseq_of_bounded
      (Metric.isBounded_Icc (-M) M)
      (fun n ↦ abs_le.mp (h n))
  exact ⟨L, φ, hφ, hL⟩

end Ch07
