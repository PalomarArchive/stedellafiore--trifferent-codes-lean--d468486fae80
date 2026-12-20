module

public import TrifferentCodes

public section

/-! The proved counterparts of the independent Challenge statements. -/

namespace Trifferent.Palomar

/-- Theorem 1: the upper exponential growth rate is strictly below 3/2. -/
theorem main : Filter.limsup (fun n : ℕ => (T n : ℝ) ^ ((1 : ℝ) / n)) Filter.atTop < 3 / 2 := by
  exact Trifferent.main

/-- Theorem 2: explicit upper bound on the maximum size for every n >= 10^12. -/
theorem T_le_explicit (n : ℕ) (hn : 10 ^ 12 ≤ n) :
    (T n : ℝ) ≤ (3 / 2 : ℝ) ^ n * Real.exp (-(10 ^ (-10 : ℤ) * n)) := by
  exact Trifferent.T_le_explicit n hn

/-- Theorem 2: the asymptotic binary logarithmic rate has an explicit gap. -/
theorem rate_le :
    Filter.limsup (fun n : ℕ => Real.logb 2 (T n) / n) Filter.atTop ≤
      Real.logb 2 (3 / 2) - 10 ^ (-10 : ℤ) / Real.log 2 := by
  exact Trifferent.rate_le

/-- Theorem 1, finite-code estimate for every n >= 10^16. -/
theorem card_lt (n : ℕ) (hn : 10 ^ 16 ≤ n) {C : Finset (Fin n → Fin 3)} (hC : IsTrifferent C) :
    (C.card : ℝ) < (3 / 2 * Real.exp (-(1 / 10 ^ 16))) ^ n := by
  exact Trifferent.card_lt n hn hC

/-- Theorem 2, strict finite-code estimate for every n >= 10^12. -/
theorem card_lt_explicit (n : ℕ) (hn : 10 ^ 12 ≤ n) {C : Finset (Fin n → Fin 3)}
    (hC : IsTrifferent C) :
    (C.card : ℝ) < (3 / 2 : ℝ) ^ n * Real.exp (-(10 ^ (-10 : ℤ) * n)) := by
  exact Trifferent.card_lt_explicit n hn hC

/-- Theorem 1, finite-length estimate on the maximum size for n >= 10^16. -/
theorem T_lt (n : ℕ) (hn : 10 ^ 16 ≤ n) : (T n : ℝ) < (3 / 2 * Real.exp (-(1 / 10 ^ 16))) ^ n := by
  exact Trifferent.T_lt n hn

/-- Theorem 2, finite-length binary logarithmic rate for n >= 10^12. -/
theorem logb_T_le (n : ℕ) (hn : 10 ^ 12 ≤ n) :
    Real.logb 2 (T n) / n ≤ Real.logb 2 (3 / 2) - 10 ^ (-10 : ℤ) / Real.log 2 := by
  exact Trifferent.logb_T_le n hn

end Trifferent.Palomar
