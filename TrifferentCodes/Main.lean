module

public import TrifferentCodes.Functional
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Theorems 1 and 2 of *The rate of trifferent codes is strictly below log₂(3/2)*

* `key1`: the proof of Section 2, with the `o(·)` terms made explicit. If a trifferent code of
  length `n ≥ 10^16` had `μ = |C| (2/3)^n ≥ e^{-n/10^16}`, then with `R` = `√(n(1 + |ln μ|))`
  rounded upwards to an even integer (`scale`), `t = R/n`, `L = 1000`, we would get
  `R ≥ 10^8`, `t ≤ 3·10⁻⁸`, `|ln μ| ≤ R/10^8` and
  `(1/2)·μ²/4 ≤ Q(e^{-L/4}) P(0) ≤ 𝒬(D) + |𝒬(P - D)| ≤ 12 e^{-R/1000}`, a contradiction.
* `key2`: the proof of Section 3, with the paper's parameters `δ = 10^{-10}`, `L = 1000`,
  `τ = 2·10⁻⁷`, `R = 2⌊τn/2⌋`, valid for all `n ≥ 10^12`.
* `main` (Theorem 1), `T_le_explicit` and `rate_le` (Theorem 2).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Finset

namespace Trifferent

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 16000000 in
/-- **Section 2, made quantitative.** For `n ≥ 10^16`, every trifferent code satisfies
`|C| (2/3)^n < e^{-n/10^16}`. -/
theorem key1 (hn : (10 : ℝ) ^ 16 ≤ Fintype.card ι) {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) :
    (C.card : ℝ) * (2 / 3 : ℝ) ^ Fintype.card ι < Real.exp (-(Fintype.card ι / 10 ^ 16)) := by
  by_contra hcon
  push_neg at hcon
  set n := Fintype.card ι with hndef
  set M := (C.card : ℝ) with hMdef
  set μ := M * (2 / 3 : ℝ) ^ n with hμdef
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hn
  have hnnat : 0 < n := by exact_mod_cast hn0
  have hμpos : 0 < μ := lt_of_lt_of_le (Real.exp_pos _) hcon
  have hMpos : 0 < M := by
    by_contra h
    push_neg at h
    have : μ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
    linarith
  have hne : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [hMdef, h0, Finset.card_empty, Nat.cast_zero] at hMpos
    exact lt_irrefl 0 hMpos
  have hμ2 : μ ≤ 2 := by
    have h1 := card_le hC
    have h2 : (3 / 2 : ℝ) ^ n * (2 / 3) ^ n = 1 := by rw [← mul_pow]; norm_num
    have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) n)
    calc μ = M * (2 / 3) ^ n := rfl
      _ ≤ 2 * (3 / 2 : ℝ) ^ n * (2 / 3) ^ n := h3
      _ = 2 := by rw [mul_assoc, h2, mul_one]
  /- `|ln μ| = o(n)`, quantitatively -/
  set ℓ := |Real.log μ| with hℓdef
  have hℓ0 : 0 ≤ ℓ := abs_nonneg _
  have hn16 : (1 : ℝ) ≤ n / 10 ^ 16 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have hℓ : ℓ ≤ n / 10 ^ 16 := by
    rcases le_total 0 (Real.log μ) with h | h
    · rw [hℓdef, abs_of_nonneg h]
      have h1 : Real.log μ ≤ Real.log 2 := Real.log_le_log hμpos hμ2
      have h2 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    · rw [hℓdef, abs_of_nonpos h]
      have h1 : Real.log (Real.exp (-(n / 10 ^ 16))) ≤ Real.log μ :=
        Real.log_le_log (Real.exp_pos _) hcon
      rw [Real.log_exp] at h1
      linarith
  /- the degree `R`: `√(n(1+|ln μ|))` rounded upwards to an even integer -/
  set s := Real.sqrt (n * (1 + ℓ)) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hssq : s ^ 2 = n * (1 + ℓ) := Real.sq_sqrt (by positivity)
  set R : ℕ := 2 * ⌈s / 2⌉₊ with hRdef
  have hRs : s ≤ (R : ℝ) := by
    rw [hRdef]; push_cast
    have := Nat.le_ceil (s / 2); linarith
  have hRs2 : (R : ℝ) ≤ s + 2 := by
    rw [hRdef]; push_cast
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ s / 2); linarith
  have hev : Even R := ⟨⌈s / 2⌉₊, by rw [hRdef]; ring⟩
  have hsn : (10 : ℝ) ^ 8 ≤ s := by
    have h1 : ((10 : ℝ) ^ 8) ^ 2 ≤ n * (1 + ℓ) := by nlinarith
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hR8 : (10 : ℝ) ^ 8 ≤ R := hsn.trans hRs
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le (by norm_num) hR8
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R := le_trans (by norm_num) hR8
    exact_mod_cast this
  have hst : s ≤ 2 * n / 10 ^ 8 := by
    have h1 : n * (1 + ℓ) ≤ (2 * n / 10 ^ 8) ^ 2 := by
      have h2 : n * ℓ ≤ n * (n / 10 ^ 16) := mul_le_mul_of_nonneg_left hℓ hn0.le
      have h3 : (n : ℝ) ≤ n * (n / 10 ^ 16) := by
        have := mul_le_mul_of_nonneg_left hn16 hn0.le
        linarith
      have e : (2 * (n : ℝ) / 10 ^ 8) ^ 2 = 4 * (n * (n / 10 ^ 16)) := by ring
      nlinarith
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at this
  have hRn : (R : ℝ) ≤ 3 * n / 10 ^ 8 := by
    have h1 : (2 : ℝ) ≤ n / 10 ^ 8 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
    have e : 3 * (n : ℝ) / 10 ^ 8 = 2 * n / 10 ^ 8 + n / 10 ^ 8 := by ring
    linarith
  set t := (R : ℝ) / n with htdef
  have htn : t * n = R := by rw [htdef]; field_simp
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 3 / 10 ^ 8 := by
    rw [htdef, div_le_iff₀ hn0]; linarith
  have hℓR : ℓ ≤ R / 10 ^ 8 := by
    have h1 : n * ℓ ≤ (R : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ hs0 hRs 2
      nlinarith
    have h2 : ℓ ^ 2 ≤ ((R : ℝ) / 10 ^ 8) ^ 2 := by
      have h3 : ℓ ^ 2 ≤ ℓ * (n / 10 ^ 16) := by nlinarith
      calc ℓ ^ 2 ≤ ℓ * (n / 10 ^ 16) := h3
        _ = n * ℓ / 10 ^ 16 := by ring
        _ ≤ (R : ℝ) ^ 2 / 10 ^ 16 := by gcongr
        _ = ((R : ℝ) / 10 ^ 8) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h2
  /- consequences for `μ` -/
  have hμinv : (3 / 2 : ℝ) ^ n / M ≤ Real.exp (R / 10 ^ 8) := by
    have e : (3 / 2 : ℝ) ^ n / M = μ⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [hμdef]
      field_simp
      rw [← mul_pow]; norm_num
    rw [e, ← Real.exp_log hμpos, ← Real.exp_neg]
    apply Real.exp_le_exp.2
    have := neg_abs_le (Real.log μ)
    linarith
  have hμlow : Real.exp (-(R / 10 ^ 8)) ≤ μ := by
    rw [← Real.exp_log hμpos]
    apply Real.exp_le_exp.2
    have := neg_abs_le (Real.log μ)
    linarith
  /- `P_zero`: `P(0) ≥ A(t)² ≥ (μ - e^{-R/2})² ≥ μ²/4` -/
  have hln2 : t ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    linarith
  have hLC : μ - Real.exp (-(R / 2 : ℝ)) ≤ LC C t := by
    have h := LC_ge hne ht0 hln2
    rw [show t * (Fintype.card ι : ℝ) / 2 = R / 2 by rw [← hndef, htn]] at h
    exact h
  have hhalf : 2 * Real.exp (-(R / 2 : ℝ)) ≤ Real.exp (-(R / 10 ^ 8)) := by
    have e : Real.exp (-(R / 2 : ℝ)) =
        Real.exp (-(R / 10 ^ 8)) * Real.exp (-((R : ℝ) / 2 - R / 10 ^ 8)) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-((R : ℝ) / 2 - R / 10 ^ 8)) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp ((R : ℝ) / 2 - R / 10 ^ 8)
      linarith
    rw [e]
    nlinarith [Real.exp_pos (-((R : ℝ) / 10 ^ 8))]
  have hLCμ : μ / 2 ≤ LC C t := by linarith
  have hP0 : μ ^ 2 / 4 ≤ wcoef C t 0 := by
    have h := wcoef_zero_ge hne t
    have h2 : (μ / 2) ^ 2 ≤ LC C t ^ 2 := pow_le_pow_left₀ (by positivity) hLCμ 2
    nlinarith
  /- Section 2.4: the functional `𝒬` with `L = 1000` -/
  have ht2 : t ≤ 2 / 10 ^ 7 := by linarith
  have hlow : 1 / 2 * wcoef C t 0 ≤ ∑ j ∈ range (n + 1), wcoef C t j * Qnode R n j :=
    test_lower C t hR1 hev
  have hdiag : ∑ j ∈ range (n + 1), dcoef C t j * Qnode R n j ≤
      2 * Real.exp (R * (-(13 / 25) * 2 / 1000 + 3 / 2 * t)) +
        2 * Real.exp (R * (-(13 / 25) + 1510000 * t)) := test_diag hC hR1 ht0 htn ht2 hnnat
  have hoff : |∑ j ∈ range (n + 1), (wcoef C t j - dcoef C t j) * Qnode R n j| ≤
      8 * ((3 / 2 : ℝ) ^ n / M) * Real.exp (-(82 / 100 * R)) :=
    test_offdiag hC hne hR1 ht0 htn ht2 hnnat
  have hsplit : ∑ j ∈ range (n + 1), wcoef C t j * Qnode R n j =
      ∑ j ∈ range (n + 1), dcoef C t j * Qnode R n j +
        ∑ j ∈ range (n + 1), (wcoef C t j - dcoef C t j) * Qnode R n j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  /- all three contributions are at most `e^{-R/1000}` up to constants -/
  have he1 : Real.exp (R * (-(13 / 25) * 2 / 1000 + 3 / 2 * t)) ≤ Real.exp (-(R / 1000 : ℝ)) := by
    apply Real.exp_le_exp.2; nlinarith
  have he2 : Real.exp (R * (-(13 / 25) + 1510000 * t)) ≤ Real.exp (-(R / 1000 : ℝ)) := by
    apply Real.exp_le_exp.2; nlinarith
  have he3 : 8 * ((3 / 2 : ℝ) ^ n / M) * Real.exp (-(82 / 100 * R)) ≤
      8 * Real.exp (-(R / 1000 : ℝ)) := by
    calc 8 * ((3 / 2 : ℝ) ^ n / M) * Real.exp (-(82 / 100 * R))
        ≤ 8 * Real.exp (R / 10 ^ 8) * Real.exp (-(82 / 100 * R)) := by gcongr
      _ = 8 * Real.exp (R / 10 ^ 8 + -(82 / 100 * R)) := by rw [Real.exp_add]; ring
      _ ≤ 8 * Real.exp (-(R / 1000 : ℝ)) := by gcongr; linarith
  have hfinal : 1 / 2 * (μ ^ 2 / 4) ≤ 12 * Real.exp (-(R / 1000 : ℝ)) := by
    have h1 : 1 / 2 * (μ ^ 2 / 4) ≤ 1 / 2 * wcoef C t 0 := by linarith
    have h2 := le_abs_self (∑ j ∈ range (n + 1), (wcoef C t j - dcoef C t j) * Qnode R n j)
    linarith
  have hμsq : Real.exp (-(2 * R / 10 ^ 8 : ℝ)) ≤ μ ^ 2 := by
    have := pow_le_pow_left₀ (Real.exp_pos _).le hμlow 2
    rw [← Real.exp_nat_mul] at this
    calc Real.exp (-(2 * R / 10 ^ 8 : ℝ)) = Real.exp (((2 : ℕ) : ℝ) * -(R / 10 ^ 8)) := by
          congr 1; push_cast; ring
      _ ≤ μ ^ 2 := this
  have hbig : 96 * Real.exp (-(R / 1000 : ℝ)) < Real.exp (-(2 * R / 10 ^ 8 : ℝ)) := by
    have e : Real.exp (-(2 * R / 10 ^ 8 : ℝ)) =
        Real.exp (-(R / 1000 : ℝ)) * Real.exp ((R : ℝ) / 1000 - 2 * R / 10 ^ 8) := by
      rw [← Real.exp_add]; ring_nf
    have h1 : (97 : ℝ) ≤ Real.exp ((R : ℝ) / 1000 - 2 * R / 10 ^ 8) := by
      have := Real.add_one_le_exp ((R : ℝ) / 1000 - 2 * R / 10 ^ 8)
      nlinarith
    rw [e]
    nlinarith [Real.exp_pos (-(R / 1000 : ℝ))]
  nlinarith

set_option maxHeartbeats 16000000 in
/-- **Section 3, explicit bound.** For `n ≥ 10^12`, every trifferent code satisfies
`μ = M (2/3)^n < e^{-δn}` with `δ = 10^{-10}`. Parameters of the paper: `L = 1000`,
`τ = 2·10⁻⁷`, `R = 2⌊τn/2⌋`, `t = R/n`. -/
theorem key2 (hn : (10 : ℝ) ^ 12 ≤ Fintype.card ι) {C : Finset (ι → Fin 3)}
    (hC : IsTrifferent C) :
    (C.card : ℝ) * (2 / 3 : ℝ) ^ Fintype.card ι < Real.exp (-(Fintype.card ι / 10 ^ 10)) := by
  by_contra hcon
  push_neg at hcon
  set n := Fintype.card ι with hndef
  set M := (C.card : ℝ) with hMdef
  set μ := M * (2 / 3 : ℝ) ^ n with hμdef
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hn
  have hnnat : 0 < n := by exact_mod_cast hn0
  have hμpos : 0 < μ := lt_of_lt_of_le (Real.exp_pos _) hcon
  have hMpos : 0 < M := by
    by_contra h
    push_neg at h
    have : μ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
    linarith
  have hne : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [hMdef, h0, Finset.card_empty, Nat.cast_zero] at hMpos
    exact lt_irrefl 0 hMpos
  /- `R = 2⌊τn/2⌋` with `τ = 2·10⁻⁷`, and `t = R/n ≤ τ` -/
  set R : ℕ := 2 * ⌊(n : ℝ) / 10 ^ 7⌋₊ with hRdef
  have hRle : (R : ℝ) ≤ 2 * n / 10 ^ 7 := by
    rw [hRdef]; push_cast
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ n / 10 ^ 7); linarith
  have hRge : 2 * (n : ℝ) / 10 ^ 7 - 2 ≤ R := by
    rw [hRdef]; push_cast
    have := Nat.lt_floor_add_one ((n : ℝ) / 10 ^ 7); linarith
  have hev : Even R := ⟨⌊(n : ℝ) / 10 ^ 7⌋₊, by rw [hRdef]; ring⟩
  have hR0 : (10 : ℝ) ^ 5 ≤ R := by linarith
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R := le_trans (by norm_num) hR0
    exact_mod_cast this
  set t := (R : ℝ) / n with htdef
  have htn : t * n = R := by rw [htdef]; field_simp
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ≤ 2 / 10 ^ 7 := by
    rw [htdef, div_le_iff₀ hn0]; linarith
  /- `μ ≥ e^{-δn}` -/
  have hμinv : (3 / 2 : ℝ) ^ n / M ≤ Real.exp (n / 10 ^ 10) := by
    have e : (3 / 2 : ℝ) ^ n / M = μ⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [hμdef]
      field_simp
      rw [← mul_pow]; norm_num
    rw [e, show Real.exp (n / 10 ^ 10) = (Real.exp (-(n / 10 ^ 10)))⁻¹ by
      rw [Real.exp_neg, inv_inv]]
    exact inv_anti₀ (Real.exp_pos _) hcon
  /- the constant coefficient: `P(0) ≥ (μ - e^{-R/2})² ≥ μ²/4`, since `τ/2 > δ` -/
  have hln2 : t ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    linarith
  have hLC : μ - Real.exp (-(R / 2 : ℝ)) ≤ LC C t := by
    have h := LC_ge hne ht0 hln2
    rw [show t * (Fintype.card ι : ℝ) / 2 = R / 2 by rw [← hndef, htn]] at h
    exact h
  have hhalf : 2 * Real.exp (-(R / 2 : ℝ)) ≤ μ := by
    have h1 : -((R : ℝ) / 2) ≤ -(n / 10 ^ 10) - 1 := by linarith
    have h2 : 2 * Real.exp (-(n / 10 ^ 10) - 1) ≤ Real.exp (-(n / 10 ^ 10)) := by
      rw [Real.exp_sub]
      have he : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      rw [mul_div_assoc']
      rw [div_le_iff₀ (Real.exp_pos _)]
      nlinarith [Real.exp_pos (-(n / 10 ^ 10 : ℝ))]
    calc 2 * Real.exp (-(R / 2 : ℝ)) ≤ 2 * Real.exp (-(n / 10 ^ 10) - 1) := by
          gcongr
      _ ≤ Real.exp (-(n / 10 ^ 10)) := h2
      _ ≤ μ := hcon
  have hLCμ : μ / 2 ≤ LC C t := by linarith
  have hP0 : μ ^ 2 / 4 ≤ wcoef C t 0 := by
    have h := wcoef_zero_ge hne t
    have h2 : (μ / 2) ^ 2 ≤ LC C t ^ 2 := pow_le_pow_left₀ (by positivity) hLCμ 2
    nlinarith
  /- Section 2.4 with `L = 1000` -/
  have hlow : 1 / 2 * wcoef C t 0 ≤ ∑ j ∈ range (n + 1), wcoef C t j * Qnode R n j :=
    test_lower C t hR1 hev
  have hdiag : ∑ j ∈ range (n + 1), dcoef C t j * Qnode R n j ≤
      2 * Real.exp (R * (-(13 / 25) * 2 / 1000 + 3 / 2 * t)) +
        2 * Real.exp (R * (-(13 / 25) + 1510000 * t)) := test_diag hC hR1 ht0 htn ht2 hnnat
  have hoff : |∑ j ∈ range (n + 1), (wcoef C t j - dcoef C t j) * Qnode R n j| ≤
      8 * ((3 / 2 : ℝ) ^ n / M) * Real.exp (-(82 / 100 * R)) :=
    test_offdiag hC hne hR1 ht0 htn ht2 hnnat
  have hsplit : ∑ j ∈ range (n + 1), wcoef C t j * Qnode R n j =
      ∑ j ∈ range (n + 1), dcoef C t j * Qnode R n j +
        ∑ j ∈ range (n + 1), (wcoef C t j - dcoef C t j) * Qnode R n j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  /- exponential rates in `n`: all three terms are `O(e^{-ρ n})`, `ρ = 2.0794·10⁻¹⁰ > 2δ` -/
  set ρ : ℝ := 20794 / 10 ^ 14 with hρ
  have hE1 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; linarith
  have hE2 : Real.exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have he1 : Real.exp (R * (-(13 / 25) * 2 / 1000 + 3 / 2 * t)) ≤ 3 * Real.exp (-(ρ * n)) := by
    have h1 : (R : ℝ) * (-(13 / 25) * 2 / 1000 + 3 / 2 * t) ≤ 1 + -(ρ * n) := by
      have ha : -(13 / 25) * 2 / 1000 + 3 / 2 * t ≤ -(10397 / 10 ^ 7) := by linarith
      have hb : (R : ℝ) * (-(13 / 25) * 2 / 1000 + 3 / 2 * t) ≤ R * (-(10397 / 10 ^ 7)) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      rw [hρ]; nlinarith
    calc Real.exp (R * (-(13 / 25) * 2 / 1000 + 3 / 2 * t)) ≤ Real.exp (1 + -(ρ * n)) :=
          Real.exp_le_exp.2 h1
      _ = Real.exp 1 * Real.exp (-(ρ * n)) := Real.exp_add _ _
      _ ≤ 3 * Real.exp (-(ρ * n)) := by gcongr
  have he2 : Real.exp (R * (-(13 / 25) + 1510000 * t)) ≤ 3 * Real.exp (-(ρ * n)) := by
    have h1 : (R : ℝ) * (-(13 / 25) + 1510000 * t) ≤ 1 + -(ρ * n) := by
      have ha : -(13 / 25) + 1510000 * t ≤ -(218 / 1000) := by linarith
      have hb : (R : ℝ) * (-(13 / 25) + 1510000 * t) ≤ R * (-(218 / 1000)) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      rw [hρ]; nlinarith
    calc Real.exp (R * (-(13 / 25) + 1510000 * t)) ≤ Real.exp (1 + -(ρ * n)) :=
          Real.exp_le_exp.2 h1
      _ = Real.exp 1 * Real.exp (-(ρ * n)) := Real.exp_add _ _
      _ ≤ 3 * Real.exp (-(ρ * n)) := by gcongr
  have he3 : 8 * ((3 / 2 : ℝ) ^ n / M) * Real.exp (-(82 / 100 * R)) ≤
      72 * Real.exp (-(ρ * n)) := by
    have h1 : (n : ℝ) / 10 ^ 10 + -(82 / 100 * R) ≤ 2 + -(ρ * n) := by rw [hρ]; nlinarith
    calc 8 * ((3 / 2 : ℝ) ^ n / M) * Real.exp (-(82 / 100 * R))
        ≤ 8 * Real.exp (n / 10 ^ 10) * Real.exp (-(82 / 100 * R)) := by gcongr
      _ = 8 * Real.exp (n / 10 ^ 10 + -(82 / 100 * R)) := by rw [Real.exp_add]; ring
      _ ≤ 8 * Real.exp (2 + -(ρ * n)) := by gcongr
      _ = 8 * (Real.exp 2 * Real.exp (-(ρ * n))) := by rw [Real.exp_add]
      _ ≤ 8 * (9 * Real.exp (-(ρ * n))) := by gcongr
      _ = 72 * Real.exp (-(ρ * n)) := by ring
  have hfinal : 1 / 2 * (μ ^ 2 / 4) ≤ 84 * Real.exp (-(ρ * n)) := by
    have h1 : 1 / 2 * (μ ^ 2 / 4) ≤ 1 / 2 * wcoef C t 0 := by linarith
    have h2 := le_abs_self (∑ j ∈ range (n + 1), (wcoef C t j - dcoef C t j) * Qnode R n j)
    linarith
  have hμsq : Real.exp (-(2 * n / 10 ^ 10 : ℝ)) ≤ μ ^ 2 := by
    have := pow_le_pow_left₀ (Real.exp_pos _).le hcon 2
    rw [← Real.exp_nat_mul] at this
    calc Real.exp (-(2 * n / 10 ^ 10 : ℝ)) = Real.exp (((2 : ℕ) : ℝ) * -(n / 10 ^ 10)) := by
          congr 1; push_cast; ring
      _ ≤ μ ^ 2 := this
  have hbig : 672 * Real.exp (-(ρ * n)) < Real.exp (-(2 * n / 10 ^ 10 : ℝ)) := by
    have e : Real.exp (-(2 * n / 10 ^ 10 : ℝ)) =
        Real.exp (-(ρ * n)) * Real.exp (ρ * n - 2 * n / 10 ^ 10) := by
      rw [← Real.exp_add]; ring_nf
    have h7 : (673 : ℝ) < Real.exp 7 := by
      have h := Real.exp_one_gt_d9
      have h2 : (2.7182818283 : ℝ) ^ 7 < Real.exp 1 ^ 7 :=
        pow_lt_pow_left₀ h (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h2
      norm_num at h2 ⊢
      linarith
    have h1 : (673 : ℝ) ≤ Real.exp (ρ * n - 2 * n / 10 ^ 10) := by
      refine h7.le.trans (Real.exp_le_exp.2 ?_)
      rw [hρ]; nlinarith
    rw [e]
    nlinarith [Real.exp_pos (-(ρ * n))]
  nlinarith

/-- **Theorem 1, explicit form from Section 2.** For `n ≥ 10^16`, every trifferent code of
length `n` has `|C| < (3/2 · e^{-10^{-16}})^n`. -/
theorem card_lt (n : ℕ) (hn : 10 ^ 16 ≤ n) {C : Finset (Fin n → Fin 3)} (hC : IsTrifferent C) :
    (C.card : ℝ) < (3 / 2 * Real.exp (-(1 / 10 ^ 16))) ^ n := by
  have hn' : (10 : ℝ) ^ 16 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact_mod_cast hn
  have h := key1 hn' hC
  rw [Fintype.card_fin] at h
  have e1 : (3 / 2 : ℝ) ^ n * (2 / 3 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) < (3 / 2) ^ n := by positivity
  have h2 := mul_lt_mul_of_pos_left h hpos
  rw [show (3 / 2 : ℝ) ^ n * ((C.card : ℝ) * (2 / 3) ^ n) = C.card by
    rw [mul_comm (C.card : ℝ), ← mul_assoc, e1, one_mul]] at h2
  rw [mul_pow, ← Real.exp_nat_mul]
  calc (C.card : ℝ) < (3 / 2) ^ n * Real.exp (-(n / 10 ^ 16)) := h2
    _ = (3 / 2) ^ n * Real.exp (n * -(1 / 10 ^ 16)) := by congr 2; ring

/-- **Theorem 2** for a single code: for `n ≥ 10^12`, `|C| < (3/2)^n e^{-10^{-10} n}`. -/
theorem card_lt_explicit (n : ℕ) (hn : 10 ^ 12 ≤ n) {C : Finset (Fin n → Fin 3)}
    (hC : IsTrifferent C) :
    (C.card : ℝ) < (3 / 2 : ℝ) ^ n * Real.exp (-(10 ^ (-10 : ℤ) * n)) := by
  have hn' : (10 : ℝ) ^ 12 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact_mod_cast hn
  have h := key2 hn' hC
  rw [Fintype.card_fin] at h
  have e1 : (3 / 2 : ℝ) ^ n * (2 / 3 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) < (3 / 2) ^ n := by positivity
  have h2 := mul_lt_mul_of_pos_left h hpos
  rw [show (3 / 2 : ℝ) ^ n * ((C.card : ℝ) * (2 / 3) ^ n) = C.card by
    rw [mul_comm (C.card : ℝ), ← mul_assoc, e1, one_mul]] at h2
  calc (C.card : ℝ) < (3 / 2) ^ n * Real.exp (-(n / 10 ^ 10)) := h2
    _ = (3 / 2) ^ n * Real.exp (-(10 ^ (-10 : ℤ) * n)) := by
        congr 2; rw [zpow_neg]; norm_num; ring

lemma T_spec (n : ℕ) : ∃ C : Finset (Fin n → Fin 3), IsTrifferent C ∧ T n = C.card := by
  classical
  have hne : ((Finset.univ : Finset (Finset (Fin n → Fin 3))).filter IsTrifferent).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx => absurd hx (Finset.notMem_empty x)⟩⟩
  obtain ⟨C, hC, hCeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  refine ⟨C, (Finset.mem_filter.1 hC).2, ?_⟩
  unfold T
  convert hCeq

lemma T_lt (n : ℕ) (hn : 10 ^ 16 ≤ n) : (T n : ℝ) < (3 / 2 * Real.exp (-(1 / 10 ^ 16))) ^ n := by
  obtain ⟨C, hC, hT⟩ := T_spec n
  rw [hT]
  exact card_lt n hn hC

/-- **Theorem 1**: `limsup_{n → ∞} T(n)^{1/n} < 3/2` (proof of Section 2). -/
theorem main : Filter.limsup (fun n : ℕ => (T n : ℝ) ^ ((1 : ℝ) / n)) Filter.atTop < 3 / 2 := by
  set β := 3 / 2 * Real.exp (-(1 / 10 ^ 16 : ℝ)) with hβ
  have hβlt : β < 3 / 2 := by
    rw [hβ]
    have : Real.exp (-(1 / 10 ^ 16 : ℝ)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    linarith
  have hβ0 : 0 ≤ β := by positivity
  refine lt_of_le_of_lt ?_ hβlt
  refine Filter.limsup_le_of_le ?_ ?_
  · exact Filter.isCoboundedUnder_le_of_le Filter.atTop
      (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · refine Filter.eventually_atTop.2 ⟨10 ^ 16, fun n hn => ?_⟩
    have hn0 : n ≠ 0 := by
      have : 0 < 10 ^ 16 := by norm_num
      omega
    have h := (T_lt n hn).le
    calc (T n : ℝ) ^ ((1 : ℝ) / n) ≤ (β ^ n) ^ ((1 : ℝ) / n) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h (by positivity)
      _ = β := by rw [one_div, Real.pow_rpow_inv_natCast hβ0 hn0]

/-- **Theorem 2**: for all `n ≥ 10^12` (in particular for all sufficiently large `n`),
`T(n) ≤ (3/2)^n exp(-10^{-10} n)`. -/
theorem T_le_explicit (n : ℕ) (hn : 10 ^ 12 ≤ n) :
    (T n : ℝ) ≤ (3 / 2 : ℝ) ^ n * Real.exp (-(10 ^ (-10 : ℤ) * n)) := by
  obtain ⟨C, hC, hT⟩ := T_spec n
  rw [hT]
  exact (card_lt_explicit n hn hC).le

/-- `log₂ T(n) / n ≤ log₂(3/2) - 10^{-10}/ln 2` for every `n ≥ 10^12`. -/
theorem logb_T_le (n : ℕ) (hn : 10 ^ 12 ≤ n) :
    Real.logb 2 (T n) / n ≤ Real.logb 2 (3 / 2) - 10 ^ (-10 : ℤ) / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn0 : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (by norm_num) hn
    linarith
  have hδ : (0 : ℝ) < 10 ^ (-10 : ℤ) := by positivity
  have hrhs : 0 ≤ Real.logb 2 (3 / 2) - 10 ^ (-10 : ℤ) / Real.log 2 := by
    unfold Real.logb
    rw [← sub_div]
    apply div_nonneg _ hl2.le
    have h1 : 10 ^ (-10 : ℤ) ≤ Real.log (3 / 2) := by
      rw [zpow_neg]
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      norm_num at h ⊢
      linarith
    linarith
  rw [div_le_iff₀ hn0]
  rcases Nat.eq_zero_or_pos (T n) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.logb_zero]
    exact mul_nonneg hrhs hn0.le
  · have hpos' : (0 : ℝ) < T n := by exact_mod_cast hpos
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos' (T_le_explicit n hn)
    rw [Real.logb_mul (by positivity) (Real.exp_pos _).ne', Real.logb_pow] at h1
    have h2 : Real.logb 2 (Real.exp (-(10 ^ (-10 : ℤ) * n))) =
        -(10 ^ (-10 : ℤ) * n) / Real.log 2 := by
      unfold Real.logb; rw [Real.log_exp]
    rw [h2] at h1
    calc Real.logb 2 (T n) ≤ n * Real.logb 2 (3 / 2) + -(10 ^ (-10 : ℤ) * n) / Real.log 2 := h1
      _ = (Real.logb 2 (3 / 2) - 10 ^ (-10 : ℤ) / Real.log 2) * n := by ring

/-- **Theorem 2, rate form**: `R₃ = limsup (1/n) log₂ T(n) ≤ log₂(3/2) - 10^{-10}/ln 2`. -/
theorem rate_le :
    Filter.limsup (fun n : ℕ => Real.logb 2 (T n) / n) Filter.atTop ≤
      Real.logb 2 (3 / 2) - 10 ^ (-10 : ℤ) / Real.log 2 := by
  refine Filter.limsup_le_of_le ?_ (Filter.eventually_atTop.2 ⟨10 ^ 12, logb_T_le⟩)
  refine Filter.isCoboundedUnder_le_of_le Filter.atTop (x := 0) (fun n => ?_)
  apply div_nonneg _ (Nat.cast_nonneg _)
  rcases Nat.eq_zero_or_pos (T n) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.logb_zero]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos)

end Trifferent
