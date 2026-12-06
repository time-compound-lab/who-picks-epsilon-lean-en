import Mathlib

/-! Chapter 6  Bounded Monotone Sequences Converge -/

namespace Ch06

-- 6.2 No number in ℚ squares to 2
example : ¬ ∃ q : ℚ, q ^ 2 = 2 := by
  rintro ⟨q, hq⟩
  have h2 : (q : ℝ) ^ 2 = 2 := by exact_mod_cast hq
  have h3 : √2 = ((|q| : ℚ) : ℝ) := by
    rw [← h2, Real.sqrt_sq_eq_abs]
    push_cast
    rfl
  exact irrational_sqrt_two.ne_rat _ h3

-- 6.5 Completeness of the reals
example (S : Set ℝ) (hne : S.Nonempty)
    (hb : BddAbove S) : ∃ s, IsLUB S s :=
  Real.exists_isLUB hne hb

-- 6.7 A bounded monotone sequence converges
theorem mono_bdd (a : ℕ → ℝ) (hmono : Monotone a)
    (hbdd : BddAbove (Set.range a)) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N,
      |a n - sSup (Set.range a)| < ε := by
  intro ε hε
  set s := sSup (Set.range a)
  have hlt : s - ε < s := by linarith
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ :=
    exists_lt_of_lt_csSup (Set.range_nonempty a) hlt
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : a N ≤ a n := hmono hn
  have h2 : a n ≤ s := le_csSup hbdd ⟨n, rfl⟩
  rw [abs_lt]
  constructor <;> linarith

-- 6.8 The Archimedean property from completeness
theorem archimedes (x : ℝ) : ∃ n : ℕ, x < n := by
  by_contra h
  push Not at h
  have hb :
      BddAbove (Set.range (fun n : ℕ ↦ (n : ℝ))) :=
    ⟨x, by rintro _ ⟨n, rfl⟩; exact h n⟩
  set s := sSup (Set.range (fun n : ℕ ↦ (n : ℝ)))
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    exists_lt_of_lt_csSup (Set.range_nonempty _)
      (show s - 1 < s by linarith)
  have h' : ((n + 1 : ℕ) : ℝ) ≤ s :=
    le_csSup hb ⟨n + 1, rfl⟩
  push_cast at h'
  linarith

-- 6.9 Comparing with Mathlib
open Filter Topology

example (a : ℕ → ℝ) (hmono : Monotone a)
    (hbdd : BddAbove (Set.range a)) :
    Tendsto a atTop (𝓝 (⨆ i, a i)) :=
  tendsto_atTop_ciSup hmono hbdd

end Ch06
