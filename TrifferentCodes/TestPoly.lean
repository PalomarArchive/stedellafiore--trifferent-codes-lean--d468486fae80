module

public import TrifferentCodes.Imports
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# The test polynomial `Q_def` of Section 2.4

`Q(z) = (1-z)^R ∑_{i<R} binom(R+i-1, i) z^i` (`Qtest`) and `1 - Q(z) = Q(1-z) =
z^R ∑_{i<R} binom(R+i-1, i) (1-z)^i` (`Ptest`). The identity `Q_symmetry` — the "problem of points":
`R` failures before `R` successes — is proved by the first-step recursion, in the
two-parameter form `A a b + B a b = 1`. Also: `Q ≥ 0` on `[0, ∞)` for even `R`, `Q ≤ 1` on
`[0,1]`, `∑ binom(R+i-1, i) ≤ 4^R`, and `1 - Q` uses the powers `R, …, 2R-1` with absolute
coefficient sum at most `8^R` (`sum_abs_kappa_le`).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Finset

namespace Trifferent

/-- `S a b w = ∑_{i ≤ b} binom(a+i, i) w^i`. -/
noncomputable def Ssum (a b : ℕ) (w : ℝ) : ℝ := ∑ i ∈ range (b + 1), ((a + i).choose i : ℝ) * w ^ i

lemma Ssum_succ_succ (a b : ℕ) (w : ℝ) :
    Ssum (a + 1) (b + 1) w = Ssum a (b + 1) w + w * Ssum (a + 1) b w := by
  unfold Ssum
  rw [Finset.sum_range_succ' _ (b + 1), Finset.sum_range_succ' (fun i => ((a + i).choose i : ℝ) * w ^ i) (b + 1)]
  rw [Finset.mul_sum]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, add_zero]
  have : ∀ i ∈ range (b + 1), ((a + 1 + (i + 1)).choose (i + 1) : ℝ) * w ^ (i + 1) =
      ((a + (i + 1)).choose (i + 1) : ℝ) * w ^ (i + 1) + w * (((a + 1 + i).choose i : ℝ) * w ^ i) := by
    intro i _
    have h : (a + 1 + (i + 1)).choose (i + 1) = (a + 1 + i).choose i + (a + (i + 1)).choose (i + 1) := by
      rw [show a + 1 + (i + 1) = (a + 1 + i) + 1 by ring, Nat.choose_succ_succ]
      congr 2
      ring
    rw [h]
    push_cast
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
  ring

/-- `A a b = z^{a+1} ∑_{i ≤ b} binom(a+i,i) (1-z)^i`. -/
noncomputable def Apts (a b : ℕ) (z : ℝ) : ℝ := z ^ (a + 1) * Ssum a b (1 - z)

/-- `B a b = (1-z)^{b+1} ∑_{j ≤ a} binom(b+j,j) z^j`. -/
noncomputable def Bpts (a b : ℕ) (z : ℝ) : ℝ := (1 - z) ^ (b + 1) * Ssum b a z

lemma geom_identity (w : ℝ) (b : ℕ) : (1 - w) * ∑ i ∈ range (b + 1), w ^ i + w ^ (b + 1) = 1 := by
  have := mul_neg_geom_sum w (b + 1)
  linarith

/-- The problem-of-points identity `A a b + B a b = 1`. -/
theorem Apts_add_Bpts (z : ℝ) : ∀ a b : ℕ, Apts a b z + Bpts a b z = 1 := by
  intro a
  induction a with
  | zero =>
    intro b
    unfold Apts Bpts Ssum
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one, range_one,
      sum_singleton, pow_zero, mul_one, Nat.choose_zero_right]
    have := geom_identity (1 - z) b
    simp only [sub_sub_cancel] at this
    linarith
  | succ a iha =>
    intro b
    induction b with
    | zero =>
      unfold Apts Bpts Ssum
      simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one, range_one,
        sum_singleton, pow_zero, mul_one, Nat.choose_zero_right]
      have := geom_identity z (a + 1)
      linarith
    | succ b ihb =>
      have hA : Apts (a + 1) (b + 1) z = z * Apts a (b + 1) z + (1 - z) * Apts (a + 1) b z := by
        unfold Apts
        rw [Ssum_succ_succ]
        ring
      have hB : Bpts (a + 1) (b + 1) z = z * Bpts a (b + 1) z + (1 - z) * Bpts (a + 1) b z := by
        unfold Bpts
        rw [Ssum_succ_succ]
        ring
      rw [hA, hB]
      have h1 := iha (b + 1)
      linear_combination z * h1 + (1 - z) * ihb

/-- `Q_R(z) = (1-z)^R ∑_{j<R} binom(R-1+j, j) z^j` (for `R ≥ 1`). -/
noncomputable def Qtest (R : ℕ) (z : ℝ) : ℝ := Bpts (R - 1) (R - 1) z

/-- `P_R(z) = z^R ∑_{i<R} binom(R-1+i, i) (1-z)^i`. -/
noncomputable def Ptest (R : ℕ) (z : ℝ) : ℝ := Apts (R - 1) (R - 1) z

lemma Qtest_eq (R : ℕ) (z : ℝ) : Qtest R z = 1 - Ptest R z := by
  have := Apts_add_Bpts z (R - 1) (R - 1)
  unfold Qtest Ptest
  linarith

lemma Qtest_formula {R : ℕ} (hR : 1 ≤ R) (z : ℝ) :
    Qtest R z = (1 - z) ^ R * ∑ j ∈ range R, ((R - 1 + j).choose j : ℝ) * z ^ j := by
  unfold Qtest Bpts Ssum
  rw [Nat.sub_add_cancel hR]

lemma Ptest_formula {R : ℕ} (hR : 1 ≤ R) (z : ℝ) :
    Ptest R z = z ^ R * ∑ i ∈ range R, ((R - 1 + i).choose i : ℝ) * (1 - z) ^ i := by
  unfold Ptest Apts Ssum
  rw [Nat.sub_add_cancel hR]

/-- `Q_R ≥ 0` on `[0, ∞)` for even `R`. -/
lemma Qtest_nonneg {R : ℕ} (hR : 1 ≤ R) (hev : Even R) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ Qtest R z := by
  rw [Qtest_formula hR]
  exact mul_nonneg (hev.pow_nonneg _) (Finset.sum_nonneg (fun j _ => by positivity))

/-- `Q_R ≤ 1` on `[0,1]`. -/
lemma Qtest_le_one {R : ℕ} (hR : 1 ≤ R) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Qtest R z ≤ 1 := by
  rw [Qtest_eq, Ptest_formula hR]
  have : 0 ≤ z ^ R * ∑ i ∈ range R, ((R - 1 + i).choose i : ℝ) * (1 - z) ^ i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity)
      (pow_nonneg (by linarith) _)))
  linarith

lemma sum_choose_le_four_pow (R : ℕ) :
    ∑ j ∈ range R, ((R - 1 + j).choose j : ℝ) ≤ 4 ^ R := by
  have h1 : ∀ j ∈ range R, ((R - 1 + j).choose j : ℝ) ≤ 2 ^ (R - 1 + j) := by
    intro j _
    exact_mod_cast Nat.choose_le_two_pow _ _
  calc ∑ j ∈ range R, ((R - 1 + j).choose j : ℝ) ≤ ∑ j ∈ range R, (2 : ℝ) ^ (R - 1 + j) :=
        Finset.sum_le_sum h1
    _ ≤ ∑ j ∈ range R, (2 : ℝ) ^ R * 2 ^ j := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ = 2 ^ R * ∑ j ∈ range R, (2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ 2 ^ R * 2 ^ R := by
        gcongr
        rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]
        norm_num
    _ = 4 ^ R := by rw [← mul_pow]; norm_num

/-- `Q_R(z) ≤ 4^R |1-z|^R max(1,z)^R` for `z ≥ 0`. -/
lemma Qtest_le {R : ℕ} (hR : 1 ≤ R) {z : ℝ} (hz : 0 ≤ z) :
    Qtest R z ≤ (4 * |1 - z| * max 1 z) ^ R := by
  rw [Qtest_formula hR]
  have hmax : 1 ≤ max 1 z := le_max_left _ _
  have h1 : ∀ j ∈ range R, ((R - 1 + j).choose j : ℝ) * z ^ j ≤
      ((R - 1 + j).choose j : ℝ) * max 1 z ^ R := by
    intro j hj
    gcongr
    calc z ^ j ≤ max 1 z ^ j := pow_le_pow_left₀ hz (le_max_right _ _) _
      _ ≤ max 1 z ^ R := pow_le_pow_right₀ hmax (le_of_lt (Finset.mem_range.1 hj))
  have hS0 : 0 ≤ ∑ j ∈ range R, ((R - 1 + j).choose j : ℝ) * z ^ j :=
    Finset.sum_nonneg (fun j _ => by positivity)
  calc (1 - z) ^ R * ∑ j ∈ range R, ((R - 1 + j).choose j : ℝ) * z ^ j
      ≤ |1 - z| ^ R * ∑ j ∈ range R, ((R - 1 + j).choose j : ℝ) * z ^ j :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_pow _ _).le) hS0
    _ ≤ |1 - z| ^ R * ∑ j ∈ range R, ((R - 1 + j).choose j : ℝ) * max 1 z ^ R :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) (by positivity)
    _ = |1 - z| ^ R * max 1 z ^ R * ∑ j ∈ range R, ((R - 1 + j).choose j : ℝ) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ |1 - z| ^ R * max 1 z ^ R * 4 ^ R := by
        gcongr; exact sum_choose_le_four_pow R
    _ = (4 * |1 - z| * max 1 z) ^ R := by rw [mul_pow, mul_pow]; ring

/-- Coefficients of the expansion of `P_R` in monomials `z^{R+l}`, `l ≤ i < R`. -/
noncomputable def kappa (R i l : ℕ) : ℝ := ((R - 1 + i).choose i : ℝ) * (i.choose l : ℝ) * (-1) ^ l

lemma Ptest_expand {R : ℕ} (hR : 1 ≤ R) (z : ℝ) :
    Ptest R z = ∑ i ∈ range R, ∑ l ∈ range (i + 1), kappa R i l * z ^ (R + l) := by
  rw [Ptest_formula hR, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show (1 - z) = (-z + 1) by ring, add_pow, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  unfold kappa
  rw [neg_pow, one_pow, pow_add]
  ring

lemma sum_abs_kappa_le (R : ℕ) :
    ∑ i ∈ range R, ∑ l ∈ range (i + 1), |kappa R i l| ≤ 8 ^ R := by
  have h1 : ∀ i ∈ range R, ∑ l ∈ range (i + 1), |kappa R i l| =
      ((R - 1 + i).choose i : ℝ) * 2 ^ i := by
    intro i _
    unfold kappa
    simp_rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, Nat.abs_cast]
    rw [← Finset.mul_sum]
    congr 1
    have := Nat.sum_range_choose i
    exact_mod_cast this
  rw [Finset.sum_congr rfl h1]
  calc ∑ i ∈ range R, ((R - 1 + i).choose i : ℝ) * 2 ^ i
      ≤ ∑ i ∈ range R, ((R - 1 + i).choose i : ℝ) * 2 ^ R :=
        Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (le_of_lt (Finset.mem_range.1 hi))) (by positivity))
    _ = 2 ^ R * ∑ i ∈ range R, ((R - 1 + i).choose i : ℝ) := by rw [← Finset.sum_mul]; ring
    _ ≤ 2 ^ R * 4 ^ R := by gcongr; exact sum_choose_le_four_pow R
    _ = 8 ^ R := by rw [← mul_pow]; norm_num

/-- `|P_R(z)| ≤ 8^R z^R` on `[0,1]`. -/
lemma abs_Ptest_le {R : ℕ} (hR : 1 ≤ R) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    |Ptest R z| ≤ 8 ^ R * z ^ R := by
  rw [Ptest_expand hR]
  calc |∑ i ∈ range R, ∑ l ∈ range (i + 1), kappa R i l * z ^ (R + l)|
      ≤ ∑ i ∈ range R, ∑ l ∈ range (i + 1), |kappa R i l * z ^ (R + l)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ i ∈ range R, ∑ l ∈ range (i + 1), |kappa R i l| * z ^ R :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun l _ => by
          rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ z ^ (R + l))]
          exact mul_le_mul_of_nonneg_left (by
            rw [pow_add]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hz0 hz1))
            (abs_nonneg _)))
    _ = (∑ i ∈ range R, ∑ l ∈ range (i + 1), |kappa R i l|) * z ^ R := by
        rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]
    _ ≤ 8 ^ R * z ^ R := by gcongr; exact sum_abs_kappa_le R

end Trifferent
