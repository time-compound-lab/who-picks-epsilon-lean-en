import Mathlib

/-! Chapter 12  Rolle and the Mean Value Theorem -/

namespace Ch12

-- 12.6 At a maximum: right slopes ≤ 0, left slopes ≥ 0
theorem slope_signs (f : ℝ → ℝ) (c : ℝ)
    (hmax : ∀ x, f x ≤ f c) :
    (∀ h > 0, (f (c + h) - f c) / h ≤ 0) ∧
      (∀ h < 0, 0 ≤ (f (c + h) - f c) / h) := by
  constructor
  · intro h hh
    apply div_nonpos_of_nonpos_of_nonneg
    · linarith [hmax (c + h)]
    · exact hh.le
  · intro h hh
    apply div_nonneg_of_nonpos
    · linarith [hmax (c + h)]
    · exact hh.le

-- 12.7 The derivative is 0 at a maximum
theorem deriv_zero_at_max (f : ℝ → ℝ) (c L : ℝ)
    (hmax : ∀ x, f x ≤ f c)
    (hd : ∀ ε > 0, ∃ δ > 0, ∀ h, 0 < |h| → |h| < δ →
      |(f (c + h) - f c) / h - L| < ε) :
    L = 0 := by
  obtain ⟨hr, hl⟩ := slope_signs f c hmax
  rcases lt_trichotomy L 0 with hL | hL | hL
  · exfalso
    obtain ⟨δ, hδ, hh⟩ := hd (-L) (by linarith)
    have hab : |-(δ / 2)| = δ / 2 := by
      rw [abs_neg, abs_of_pos (by positivity)]
    have e := hh (-(δ / 2)) (by rw [hab]; positivity)
      (by rw [hab]; linarith)
    have s := hl (-(δ / 2)) (by linarith)
    rw [abs_lt] at e
    linarith
  · exact hL
  · exfalso
    obtain ⟨δ, hδ, hh⟩ := hd L hL
    have hab : |δ / 2| = δ / 2 :=
      abs_of_pos (by positivity)
    have e := hh (δ / 2) (by rw [hab]; positivity)
      (by rw [hab]; linarith)
    have s := hr (δ / 2) (by positivity)
    rw [abs_lt] at e
    linarith

-- 12.8 Rolle's theorem and the mean value theorem
example (f f' : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hfab : f a = f b)
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Set.Ioo a b, f' c = 0 :=
  exists_hasDerivAt_eq_zero hab hf hfab hd

example (f f' : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Set.Ioo a b, f' c = (f b - f a) / (b - a) :=
  exists_hasDerivAt_eq_slope f f' hab hf hd

-- 12.9 Zero derivative means constant
example (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (h : ∀ x, deriv f x = 0) (x y : ℝ) : f x = f y :=
  is_const_of_deriv_eq_zero hf h x y

end Ch12
