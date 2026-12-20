module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

/-!
# The rate of trifferent codes is strictly below log2(3/2)

A trifferent code is a finite family of ternary words in which every three
pairwise distinct words have a coordinate with three distinct symbols.
`T n` is the maximum cardinality of such a family of length n.

The first principal theorem proves that the upper exponential growth rate
is strictly below 3/2. The second gives the explicit estimate
T(n) <= (3/2)^n exp(-10^(-10) n) for n >= 10^12, and the corresponding
upper bound on the asymptotic binary logarithmic rate.

Source: the manuscript by Filippo Girardi, Stefano Della Fiore, Ludovico
Lami and Marco Dalai, as identified in the supplied Lean development.
-/

namespace Trifferent

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A set `C ⊆ {0,1,2}^ι` is *trifferent* if any three distinct members have a coordinate
at which their symbols are pairwise different. -/
def IsTrifferent (C : Finset (ι → Fin 3)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
    ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i

end

open Classical in
/-- `T(n)`: the largest size of a trifferent code in `{0,1,2}^n`. -/
noncomputable def T (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n → Fin 3))).filter IsTrifferent).sup Finset.card

end Trifferent

namespace Trifferent.Palomar

/-- Theorem 1: the upper exponential growth rate is strictly below 3/2. -/
theorem main : Filter.limsup (fun n : ℕ => (T n : ℝ) ^ ((1 : ℝ) / n)) Filter.atTop < 3 / 2 := by
  sorry

/-- Theorem 2: explicit upper bound on the maximum size for every n >= 10^12. -/
theorem T_le_explicit (n : ℕ) (hn : 10 ^ 12 ≤ n) :
    (T n : ℝ) ≤ (3 / 2 : ℝ) ^ n * Real.exp (-(10 ^ (-10 : ℤ) * n)) := by
  sorry

/-- Theorem 2: the asymptotic binary logarithmic rate has an explicit gap. -/
theorem rate_le :
    Filter.limsup (fun n : ℕ => Real.logb 2 (T n) / n) Filter.atTop ≤
      Real.logb 2 (3 / 2) - 10 ^ (-10 : ℤ) / Real.log 2 := by
  sorry

/-- Theorem 1, finite-code estimate for every n >= 10^16. -/
theorem card_lt (n : ℕ) (hn : 10 ^ 16 ≤ n) {C : Finset (Fin n → Fin 3)} (hC : IsTrifferent C) :
    (C.card : ℝ) < (3 / 2 * Real.exp (-(1 / 10 ^ 16))) ^ n := by
  sorry

/-- Theorem 2, strict finite-code estimate for every n >= 10^12. -/
theorem card_lt_explicit (n : ℕ) (hn : 10 ^ 12 ≤ n) {C : Finset (Fin n → Fin 3)}
    (hC : IsTrifferent C) :
    (C.card : ℝ) < (3 / 2 : ℝ) ^ n * Real.exp (-(10 ^ (-10 : ℤ) * n)) := by
  sorry

/-- Theorem 1, finite-length estimate on the maximum size for n >= 10^16. -/
theorem T_lt (n : ℕ) (hn : 10 ^ 16 ≤ n) : (T n : ℝ) < (3 / 2 * Real.exp (-(1 / 10 ^ 16))) ^ n := by
  sorry

/-- Theorem 2, finite-length binary logarithmic rate for n >= 10^12. -/
theorem logb_T_le (n : ℕ) (hn : 10 ^ 12 ≤ n) :
    Real.logb 2 (T n) / n ≤ Real.logb 2 (3 / 2) - 10 ^ (-10 : ℤ) / Real.log 2 := by
  sorry

end Trifferent.Palomar
