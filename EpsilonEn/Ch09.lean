import Mathlib

/-! Chapter 9  The Intermediate Value Theorem -/

namespace Ch09

-- 9.2 In ℚ, x² − 2 never hits 0
example : ¬ ∃ q : ℚ, q ^ 2 - 2 = 0 := by
  rintro ⟨q, hq⟩
  have h2 : (q : ℝ) ^ 2 = 2 := by
    have : q ^ 2 = 2 := by linarith
    exact_mod_cast this
  have h3 : √2 = ((|q| : ℚ) : ℝ) := by
    rw [← h2, Real.sqrt_sq_eq_abs]
    push_cast
    rfl
  exact irrational_sqrt_two.ne_rat _ h3

-- 9.6 The intermediate value theorem
theorem ivt (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : ∀ c, ∀ ε > 0, ∃ δ > 0, ∀ x,
      |x - c| < δ → |f x - f c| < ε)
    (ha : f a < 0) (hb : 0 < f b) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ f c = 0 := by
  set S := {x | a ≤ x ∧ x ≤ b ∧ f x ≤ 0}
  have hne : S.Nonempty := ⟨a, le_refl a, hab, ha.le⟩
  have hbdd : BddAbove S := ⟨b, fun x hx ↦ hx.2.1⟩
  set c := sSup S
  have hac : a ≤ c :=
    le_csSup hbdd ⟨le_refl a, hab, ha.le⟩
  have hcb : c ≤ b := csSup_le hne (fun x hx ↦ hx.2.1)
  refine ⟨c, hac, hcb, ?_⟩
  rcases lt_trichotomy (f c) 0 with hlt | heq | hgt
  · -- if f c < 0, S has points a bit right of c
    exfalso
    obtain ⟨δ, hδ, h⟩ := hf c (-(f c)) (by linarith)
    have hcb' : c < b := by
      rcases hcb.lt_or_eq with h' | h'
      · exact h'
      · rw [h'] at hlt
        linarith
    set x := min (c + δ / 2) b
    have hx₁ : c < x := lt_min (by linarith) hcb'
    have hx₂ : x ≤ c + δ / 2 := min_le_left _ _
    have hxS : x ∈ S := by
      refine ⟨by linarith, min_le_right _ _, ?_⟩
      have hxc : |x - c| < δ := by
        rw [abs_lt]
        constructor <;> linarith
      have h' := h x hxc
      rw [abs_lt] at h'
      linarith
    have := le_csSup hbdd hxS
    linarith
  · exact heq
  · -- if f c > 0, c - δ is an upper bound of S
    exfalso
    obtain ⟨δ, hδ, h⟩ := hf c (f c) hgt
    have hub : ∀ x ∈ S, x ≤ c - δ := by
      intro x hx
      by_contra hcon
      push Not at hcon
      have hxc : x ≤ c := le_csSup hbdd hx
      have hd : |x - c| < δ := by
        rw [abs_lt]
        constructor <;> linarith
      have h' := h x hd
      rw [abs_lt] at h'
      linarith [hx.2.2]
    have := csSup_le hne hub
    linarith

-- 9.8 Comparing with Mathlib
example (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (ha : f a < 0) (hb : 0 < f b) :
    ∃ c ∈ Set.Icc a b, f c = 0 :=
  intermediate_value_Icc hab hf ⟨ha.le, hb.le⟩

end Ch09
