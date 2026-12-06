import Mathlib

/-! Chapter 4  Products of Convergent Sequences -/

namespace Ch04

-- 4.5 Add and subtract
theorem add_sub_trick (x y A B : ℝ) :
    |x * y - A * B|
      ≤ |x| * |y - B| + |B| * |x - A| := by
  calc |x * y - A * B|
      = |x * (y - B) + B * (x - A)| := by ring_nf
    _ ≤ |x * (y - B)| + |B * (x - A)| :=
        abs_add_le _ _
    _ = |x| * |y - B| + |B| * |x - A| := by
        rw [abs_mul, abs_mul]

-- 4.6 A convergent sequence is bounded
theorem bounded (a : ℕ → ℝ) (A : ℝ)
    (ha : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - A| < ε) :
    ∃ M > 0, ∀ n, |a n| ≤ M := by
  obtain ⟨N, hN⟩ := ha 1 one_pos
  refine ⟨|A| + 1 + ∑ i ∈ Finset.range N, |a i|,
    by positivity, fun n ↦ ?_⟩
  have hs : 0 ≤ ∑ i ∈ Finset.range N, |a i| := by
    positivity
  rcases lt_or_ge n N with h | h
  · have : |a n| ≤ ∑ i ∈ Finset.range N, |a i| :=
      Finset.single_le_sum
        (fun i _ ↦ abs_nonneg (a i))
        (Finset.mem_range.mpr h)
    linarith [abs_nonneg A]
  · have h1 := hN n h
    have h2 : |a n| ≤ |a n - A| + |A| := by
      calc |a n| = |(a n - A) + A| := by ring_nf
        _ ≤ |a n - A| + |A| := abs_add_le _ _
    linarith

-- 4.7 The limit of a product
theorem seq_mul (a b : ℕ → ℝ) (A B : ℝ)
    (ha : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - A| < ε)
    (hb : ∀ ε > 0, ∃ N, ∀ n ≥ N, |b n - B| < ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N,
      |a n * b n - A * B| < ε := by
  intro ε hε
  obtain ⟨M, hM, hbd⟩ := bounded a A ha
  have hK : 0 < |B| + 1 := by positivity
  obtain ⟨N₁, h₁⟩ := ha (ε / (2 * (|B| + 1)))
    (by positivity)
  obtain ⟨N₂, h₂⟩ := hb (ε / (2 * M)) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have e₁ := h₁ n (le_of_max_le_left hn)
  have e₂ := h₂ n (le_of_max_le_right hn)
  have t₁ : |a n| * |b n - B| < ε / 2 := by
    calc |a n| * |b n - B| ≤ M * |b n - B| := by
          gcongr
          exact hbd n
      _ < M * (ε / (2 * M)) :=
          mul_lt_mul_of_pos_left e₂ hM
      _ = ε / 2 := by field_simp
  have t₂ : |B| * |a n - A| < ε / 2 := by
    calc |B| * |a n - A| ≤ (|B| + 1) * |a n - A| := by
          gcongr
          linarith
      _ < (|B| + 1) * (ε / (2 * (|B| + 1))) :=
          mul_lt_mul_of_pos_left e₁ hK
      _ = ε / 2 := by field_simp
  calc |a n * b n - A * B|
      ≤ |a n| * |b n - B| + |B| * |a n - A| :=
        add_sub_trick _ _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

-- 4.8 Comparing with Mathlib
open Filter Topology

example (a b : ℕ → ℝ) (A B : ℝ)
    (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun n ↦ a n * b n) atTop (𝓝 (A * B)) :=
  ha.mul hb

end Ch04
