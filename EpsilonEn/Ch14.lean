import Mathlib

/-! Chapter 14  What Is the Exponential Function? -/

namespace Ch14

-- 14.5 exp is the sum of a power series
example (x : ℝ) :
    Real.exp x = ∑' n : ℕ, x ^ n / n.factorial := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine tsum_congr fun n ↦ ?_
  rw [smul_eq_mul, div_eq_inv_mul]

-- 14.7 The coefficient identity (binomial, factorial)
theorem exp_coeff (a b : ℝ) (n : ℕ) :
    (a + b) ^ n / n.factorial =
      ∑ k ∈ Finset.range (n + 1),
        a ^ k / k.factorial *
          (b ^ (n - k) / (n - k).factorial) := by
  rw [add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h := Nat.choose_mul_factorial_mul_factorial hk'
  have hc : (n.choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk').ne'
  rw [← h]
  push_cast
  field_simp

-- 14.8 The law of exponents
example (a b : ℝ) :
    Real.exp (a + b) = Real.exp a * Real.exp b :=
  Real.exp_add a b

-- Column: the alternating harmonic series, no sum
theorem alt_not_summable :
    ¬ Summable
      (fun n : ℕ ↦ (-1 : ℝ) ^ n / (n + 1)) := by
  intro h
  have h2 := summable_abs_iff.mpr h
  have e : (fun n : ℕ ↦ |(-1 : ℝ) ^ n / (n + 1)|)
      = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
    funext n
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity)]
  rw [e] at h2
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff 1).mp
      (by simpa [Nat.cast_add] using h2))

example : ∑' n : ℕ, (-1 : ℝ) ^ n / (n + 1) = 0 :=
  tsum_eq_zero_of_not_summable alt_not_summable

end Ch14
