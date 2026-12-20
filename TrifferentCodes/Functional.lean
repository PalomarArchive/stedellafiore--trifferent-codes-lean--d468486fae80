module

public import TrifferentCodes.Elementary
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The linear functional `𝒬` of Section 2.4, with `L = 1000`

`𝒬(G) = ∑_{j ≤ n} [s^j]G · Q(e^{L(j/n - 1/4)})` (`functional_def`). We prove, for `t n = R`,
`R ≥ 1` and `0 ≤ t ≤ 2·10⁻⁷ = τ`, the three estimates shared by the proofs of Theorems 1 and 2:

* `test_lower`: `Q(e^{-L/4}) ≥ 1/2` and `P(0) Q(e^{-L/4}) ≤ 𝒬(P)` (`Q_at_zero`, `final_decomposition`);
* `test_diag`: `𝒬(D) ≤ 2 e^{R(-2β/L + 3t/2)} + 2 e^{R(-β + 1.51·10⁶ t)}` with `β ≥ 0.52`
  (`Q_upper`, `evaluation_identity`, `D_exact` at `v = -4t` and `v = 4Lt`: `diag_functional`);
* `test_offdiag`: `|𝒬(P - D)| ≤ 8 ((3/2)^n/|C|) e^{-0.82 R}` (`offdiag_functional`, using
  `c₀ L = 7.9 > 5 + ln 8`).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Finset

namespace Trifferent

/-- The value of the test polynomial at the node of degree `j`: `Q(e^{L(j/n - 1/4)})`, `L = 1000`. -/
noncomputable def Qnode (R n j : ℕ) : ℝ := Qtest R (Real.exp (1000 * ((j : ℝ) / n - 1 / 4)))

lemma Qnode_nonneg {R : ℕ} (hR1 : 1 ≤ R) (hev : Even R) (n j : ℕ) : 0 ≤ Qnode R n j :=
  Qtest_nonneg hR1 hev (Real.exp_pos _).le

/-- `(Q_at_zero)`: `Q(e^{-L/4}) ≥ 1 - (8 e^{-L/4})^R ≥ 1/2`. -/
lemma Qnode_zero {R : ℕ} (hR1 : 1 ≤ R) (n : ℕ) : 1 / 2 ≤ Qnode R n 0 := by
  unfold Qnode
  simp only [Nat.cast_zero, zero_div, zero_sub]
  rw [Qtest_eq]
  set z0 := Real.exp (1000 * (-(1 / 4)) : ℝ) with hz0
  have hz00 : 0 ≤ z0 := (Real.exp_pos _).le
  have hz01 : z0 ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hP := abs_Ptest_le hR1 hz00 hz01
  have h8 : 8 * z0 ≤ 1 / 2 := by
    have h250 : (16 : ℝ) ≤ Real.exp 250 := by
      have := Real.add_one_le_exp (250 : ℝ); linarith
    have e : z0 = (Real.exp 250)⁻¹ := by rw [hz0, ← Real.exp_neg]; norm_num
    rw [e, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have h8R : 8 ^ R * z0 ^ R ≤ 1 / 2 := by
    rw [← mul_pow]
    calc (8 * z0) ^ R ≤ (1 / 2) ^ R := pow_le_pow_left₀ (by positivity) h8 R
      _ ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hR1
      _ = 1 / 2 := by norm_num
  have := (abs_le.1 (hP.trans h8R)).2
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `(final_decomposition)`, first inequality: `P(0) Q(e^{-L/4}) ≤ 𝒬(P)`, and `Q(e^{-L/4}) ≥ 1/2`. -/
lemma test_lower (C : Finset (ι → Fin 3)) (t : ℝ) {R : ℕ} (hR1 : 1 ≤ R) (hev : Even R) :
    1 / 2 * wcoef C t 0 ≤
      ∑ j ∈ range (Fintype.card ι + 1), wcoef C t j * Qnode R (Fintype.card ι) j := by
  have h1 : Qnode R (Fintype.card ι) 0 * wcoef C t 0 ≤
      ∑ j ∈ range (Fintype.card ι + 1), wcoef C t j * Qnode R (Fintype.card ι) j := by
    have := Finset.single_le_sum (f := fun j => wcoef C t j * Qnode R (Fintype.card ι) j)
      (fun j _ => mul_nonneg (wcoef_nonneg C t j) (Qnode_nonneg hR1 hev _ j))
      (Finset.mem_range.2 (Nat.succ_pos (Fintype.card ι)))
    simpa [mul_comm] using this
  have h2 := Qnode_zero hR1 (Fintype.card ι)
  have h3 := wcoef_nonneg C t 0
  nlinarith

/-- The bound `D_exact` at `v = 4Lt = 4000 t`, for `t ≤ 2·10⁻⁷`. -/
lemma diag_pos_bound {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 2 / 10 ^ 7) :
    Dpoly C t (Real.exp (4000 * t)) * Real.exp (-(4000 * t * Fintype.card ι / 4)) ≤
      2 * Real.exp (1510000 * (Fintype.card ι * t ^ 2)) := by
  refine (diag_pos hC ht0 (by positivity : (0 : ℝ) ≤ 4000 * t)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.2
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hw0 : 0 ≤ 2 * t + 4000 * t / 2 + (4000 * t) ^ 2 / 8 := by positivity
  have hw1 : 2 * t + 4000 * t / 2 + (4000 * t) ^ 2 / 8 ≤ 20024 / 10 * t := by nlinarith
  have hw2 : (2 * t + 4000 * t / 2 + (4000 * t) ^ 2 / 8) ^ 2 ≤ (20024 / 10 * t) ^ 2 :=
    pow_le_pow_left₀ hw0 hw1 2
  have hin : (4000 * t) ^ 2 / 16 + (2 * t + 4000 * t / 2 + (4000 * t) ^ 2 / 8) ^ 2 / 8 ≤
      1510000 * t ^ 2 := by nlinarith
  nlinarith

/-- **(diag_functional)**: `𝒬(D) ≤ (16/27)^{2R/L} e^R D(e^{-4t}) + (16/27)^R e^{-LR} D(e^{4Lt})`,
bounded with `D_exact` and `ln(27/16) ≥ 0.52`. -/
theorem test_diag {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) {t : ℝ} {R : ℕ} (hR1 : 1 ≤ R)
    (ht0 : 0 ≤ t) (htn : t * Fintype.card ι = R) (ht1 : t ≤ 2 / 10 ^ 7)
    (hn : 0 < Fintype.card ι) :
    ∑ j ∈ range (Fintype.card ι + 1), dcoef C t j * Qnode R (Fintype.card ι) j ≤
      2 * Real.exp (R * (-(13 / 25) * 2 / 1000 + 3 / 2 * t)) +
        2 * Real.exp (R * (-(13 / 25) + 1510000 * t)) := by
  set n := Fintype.card ι with hndef
  set x : ℕ → ℝ := fun j => (j : ℝ) / n - 1 / 4 with hx
  set lq := Real.log (16 / 27) with hlqdef
  have hlq : lq ≤ -(13 / 25) := log_q_le
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hnt : (n : ℝ) * t ^ 2 = R * t := by rw [← htn]; ring
  have h17 : ∀ j, dcoef C t j * Qnode R n j ≤
      Real.exp (2 * R * lq / 1000) * (dcoef C t j * Real.exp ((-4 * t) * n * x j)) +
        Real.exp (R * lq) * (dcoef C t j * Real.exp ((4000 * t) * n * x j)) := by
    intro j
    have h := Qtest_two_point hR1 (by norm_num : (2 : ℝ) ≤ 1000) (1000 * x j)
    have e1 : 2 * R * lq / 1000 - 4 * R * (1000 * x j) / 1000 =
        2 * R * lq / 1000 + (-4 * t) * n * x j := by
      rw [show (-4 * t) * (n : ℝ) * x j = -4 * (t * n) * x j by ring, htn]; ring
    have e2 : R * lq + 4 * R * (1000 * x j) = R * lq + (4000 * t) * n * x j := by
      rw [show (4000 * t) * (n : ℝ) * x j = 4000 * (t * n) * x j by ring, htn]; ring
    rw [e1, e2, Real.exp_add, Real.exp_add] at h
    have hd := dcoef_nonneg C t j
    calc dcoef C t j * Qnode R n j ≤ dcoef C t j * (Real.exp (2 * R * lq / 1000) *
          Real.exp ((-4 * t) * n * x j) + Real.exp (R * lq) * Real.exp ((4000 * t) * n * x j)) :=
          mul_le_mul_of_nonneg_left h hd
      _ = _ := by ring
  have hD1 : ∑ j ∈ range (n + 1), dcoef C t j * Real.exp ((-4 * t) * n * x j) ≤
      2 * Real.exp (3 / 2 * (R * t)) := by
    rw [sum_exp_x _ hn]
    change Dpoly C t (Real.exp (-4 * t)) * Real.exp (-(-4 * t * n / 4)) ≤ _
    rw [← hnt]
    exact diag_neg hC ht0
  have hD2 : ∑ j ∈ range (n + 1), dcoef C t j * Real.exp ((4000 * t) * n * x j) ≤
      2 * Real.exp (1510000 * (R * t)) := by
    rw [sum_exp_x _ hn]
    change Dpoly C t (Real.exp (4000 * t)) * Real.exp (-(4000 * t * n / 4)) ≤ _
    rw [← hnt]
    exact diag_pos_bound hC ht0 ht1
  calc ∑ j ∈ range (n + 1), dcoef C t j * Qnode R n j
      ≤ ∑ j ∈ range (n + 1), (Real.exp (2 * R * lq / 1000) *
          (dcoef C t j * Real.exp ((-4 * t) * n * x j)) +
            Real.exp (R * lq) * (dcoef C t j * Real.exp ((4000 * t) * n * x j))) :=
        Finset.sum_le_sum (fun j _ => h17 j)
    _ = Real.exp (2 * R * lq / 1000) *
          ∑ j ∈ range (n + 1), dcoef C t j * Real.exp ((-4 * t) * n * x j) +
        Real.exp (R * lq) * ∑ j ∈ range (n + 1), dcoef C t j * Real.exp ((4000 * t) * n * x j) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ Real.exp (2 * R * lq / 1000) * (2 * Real.exp (3 / 2 * (R * t))) +
        Real.exp (R * lq) * (2 * Real.exp (1510000 * (R * t))) := by gcongr
    _ = 2 * Real.exp (2 * R * lq / 1000 + 3 / 2 * (R * t)) +
        2 * Real.exp (R * lq + 1510000 * (R * t)) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ 2 * Real.exp (R * (-(13 / 25) * 2 / 1000 + 3 / 2 * t)) +
        2 * Real.exp (R * (-(13 / 25) + 1510000 * t)) := by
        have h1 : (R : ℝ) * lq ≤ R * (-(13 / 25)) := mul_le_mul_of_nonneg_left hlq hR0
        gcongr
        · nlinarith
        · nlinarith

set_option maxHeartbeats 4000000 in
/-- **(offdiag_functional)**: `|𝒬(P - D)| ≤ 8^R · 8 ((3/2)^n/|C|) e^{(5 - 7.9)R} ≤
8 ((3/2)^n/|C|) e^{-0.82 R}`, from `f(1) = 0`, the coefficients of `1 - Q` and `offdiag_bound`. -/
theorem test_offdiag {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) (hne : C.Nonempty) {t : ℝ}
    {R : ℕ} (hR1 : 1 ≤ R) (ht0 : 0 ≤ t) (htn : t * Fintype.card ι = R) (ht1 : t ≤ 2 / 10 ^ 7)
    (hn : 0 < Fintype.card ι) :
    |∑ j ∈ range (Fintype.card ι + 1), (wcoef C t j - dcoef C t j) * Qnode R (Fintype.card ι) j| ≤
      8 * ((3 / 2 : ℝ) ^ Fintype.card ι / C.card) * Real.exp (-(82 / 100 * R)) := by
  set n := Fintype.card ι with hndef
  set M := (C.card : ℝ) with hMdef
  set x : ℕ → ℝ := fun j => (j : ℝ) / n - 1 / 4 with hx
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1
  have hMpos : 0 < M := by rw [hMdef]; exact_mod_cast hne.card_pos
  have hBn : 0 ≤ (3 / 2 : ℝ) ^ n / M := by positivity
  have hsum0 : ∑ j ∈ range (n + 1), (wcoef C t j - dcoef C t j) = 0 := by
    have h := W_one_eq_D_one hC t
    unfold Wpoly Dpoly at h
    simp only [one_pow, mul_one] at h
    rw [Finset.sum_sub_distrib, h, sub_self]
  set X : ℕ → ℝ := fun l => ∑ j ∈ range (n + 1),
    (wcoef C t j - dcoef C t j) * Real.exp (1000 * x j) ^ (R + l) with hX
  have hexpand : ∑ j ∈ range (n + 1), (wcoef C t j - dcoef C t j) * Qnode R n j =
      -∑ i ∈ range R, ∑ l ∈ range (i + 1), kappa R i l * X l := by
    have h1 : ∀ j, Qnode R n j = 1 - Ptest R (Real.exp (1000 * x j)) := fun j => Qtest_eq R _
    have h2 : ∑ j ∈ range (n + 1), (wcoef C t j - dcoef C t j) * Qnode R n j =
        ∑ j ∈ range (n + 1), (wcoef C t j - dcoef C t j) -
          ∑ j ∈ range (n + 1), (wcoef C t j - dcoef C t j) * Ptest R (Real.exp (1000 * x j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by rw [h1 j]; ring)
    rw [h2, hsum0, zero_sub]
    congr 1
    simp_rw [Ptest_expand hR1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hX, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hXb : ∀ l, l < R → |X l| ≤ 8 * ((3 / 2 : ℝ) ^ n / M) * Real.exp (-(29 / 10 * R)) := by
    intro l hl
    set c : ℝ := 1000 * ((R + l : ℕ) : ℝ) / n with hc
    have hc0 : 0 < c := by rw [hc]; positivity
    have hRl : ((R + l : ℕ) : ℝ) ≤ 2 * R := by
      have : R + l ≤ 2 * R := by omega
      exact_mod_cast this
    have hc1 : c ≤ 1 / 2500 := by
      rw [hc, div_le_iff₀ hn0]
      have h2 : (R : ℝ) ≤ 2 / 10 ^ 7 * n := by rw [← htn]; nlinarith
      nlinarith
    have hcn : c * n = 1000 * ((R + l : ℕ) : ℝ) := by rw [hc]; field_simp
    have e : ∀ j, Real.exp (1000 * x j) ^ (R + l) = Real.exp (c * n * x j) := by
      intro j
      rw [← Real.exp_nat_mul, hcn]; ring_nf
    have hXe : X l = (Wpoly C t (Real.exp c) - Dpoly C t (Real.exp c)) *
        Real.exp (-(c * n / 4)) := by
      simp only [hX]
      rw [Finset.sum_congr rfl (fun j _ =>
        congrArg (fun y => (wcoef C t j - dcoef C t j) * y) (e j))]
      rw [sum_exp_x _ hn]
      congr 1
      unfold Wpoly Dpoly
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have h13 := comparison_exp hC hne ht0 hc0 hc1
    rw [hXe, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    have hcR : 79 / 10000 * (c * n) ≥ 79 / 10 * (R : ℝ) := by
      rw [hcn]
      have : (R : ℝ) ≤ ((R + l : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right R l
      nlinarith
    calc Real.exp (-(c * Fintype.card ι / 4)) *
          |Wpoly C t (Real.exp c) - Dpoly C t (Real.exp c)|
        ≤ 8 * ((3 / 2 : ℝ) ^ Fintype.card ι / C.card) *
            Real.exp (5 * t * Fintype.card ι - 79 / 10000 * (c * Fintype.card ι)) := h13
      _ ≤ 8 * ((3 / 2 : ℝ) ^ n / M) * Real.exp (-(29 / 10 * R)) := by
          rw [← hndef, ← hMdef]
          gcongr
          have : 5 * t * n = 5 * R := by rw [mul_assoc, htn]
          linarith
  have hkap := sum_abs_kappa_le R
  have h8 : (8 : ℝ) ^ R ≤ Real.exp (208 / 100 * R) := by
    have h1 : Real.log 8 ≤ 208 / 100 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast; linarith
    calc (8 : ℝ) ^ R = Real.exp (Real.log 8) ^ R := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp (R * Real.log 8) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (208 / 100 * R) := by
          apply Real.exp_le_exp.2; nlinarith
  set B := 8 * ((3 / 2 : ℝ) ^ n / M) * Real.exp (-(29 / 10 * R)) with hB
  have hB0 : 0 ≤ B := by positivity
  rw [hexpand, abs_neg]
  calc |∑ i ∈ range R, ∑ l ∈ range (i + 1), kappa R i l * X l|
      ≤ ∑ i ∈ range R, ∑ l ∈ range (i + 1), |kappa R i l| * B := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i hi => ?_))
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l hl => ?_))
        rw [abs_mul]
        have hlR : l < R := by
          have := Finset.mem_range.1 hi; have := Finset.mem_range.1 hl; omega
        exact mul_le_mul_of_nonneg_left (hXb l hlR) (abs_nonneg _)
    _ = (∑ i ∈ range R, ∑ l ∈ range (i + 1), |kappa R i l|) * B := by
        rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]
    _ ≤ 8 ^ R * B := by gcongr
    _ ≤ Real.exp (208 / 100 * R) * B := by gcongr
    _ = 8 * ((3 / 2 : ℝ) ^ n / M) * Real.exp (208 / 100 * R + -(29 / 10 * R)) := by
        rw [hB, Real.exp_add]; ring
    _ ≤ 8 * ((3 / 2 : ℝ) ^ n / M) * Real.exp (-(82 / 100 * R)) := by
        gcongr; linarith

end Trifferent
