module

public import TrifferentCodes.Comparison
public import TrifferentCodes.TestPoly

@[expose] public section

/-!
# Sections 2.3 and 2.4: estimates on `P - D`, on `D`, and on the test polynomial

* `comparison_paper`: `offdiag_p`,
  `|P(1+2p) - D(1+2p)| ≤ 8 e^{5R} ((3/2)^n/|C|) (1 + (2λ/3 - 1) p)^n`, `R = tn`;
* `comparison_exp`: `offdiag_bound` with the explicit constant `c₀ = 0.0079` of Section 3, valid
  for `0 < u ≤ 0.0004`;
* `diag_moment`, `diag_neg`, `diag_pos`: `D_exact`, `e^{-nv/4} D(e^v) ≤ 2 exp(n(v²/16 + w²/8))`;
* `sum_exp_x`: `evaluation_identity`;
* `Qtest_two_point`: `Q_upper`, `Q(z) ≤ (16/27)^{2R/L} z^{-4R/L} + (16/27)^R z^{4R}` for `L ≥ 2`.

Here `P = Wpoly C t` (`P_def`) and `D = Dpoly C t` (`D_def`).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Finset

namespace Trifferent

/-! ### Elementary numerical facts -/

/-- `e^x ≤ 1 + x + x²/2 + 2x³/9` for `0 ≤ x ≤ 1`. -/
lemma exp_le_cubic {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + 2 * x ^ 3 / 9 := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1) (n := 3) (by norm_num)
  rw [abs_of_nonneg h0] at h
  have h2 := (abs_le.1 h).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
  norm_num at h2
  linarith

lemma exp_le_one_add_sq {y : ℝ} (hy : |y| ≤ 1) : Real.exp y ≤ 1 + y + y ^ 2 := by
  have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hy)).2
  linarith

/-- `ln(16/27) ≤ -0.52`, i.e. `q = 16/27 ≤ e^{-0.52}`. -/
lemma log_q_le : Real.log (16 / 27) ≤ -(13 / 25) := by
  rw [Real.log_le_iff_le_exp (by norm_num), Real.exp_neg]
  have h := exp_le_cubic (by norm_num : (0 : ℝ) ≤ 13 / 25) (by norm_num)
  rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  calc Real.exp (13 / 25) ≤ 1 + 13 / 25 + (13 / 25) ^ 2 / 2 + 2 * (13 / 25) ^ 3 / 9 := h
    _ ≤ (16 / 27)⁻¹ := by norm_num

/-- `max_{0 ≤ w ≤ 1} 4 w² (1 - w) = 16/27`. -/
lemma four_sq_mul_le {w : ℝ} (hw0 : 0 ≤ w) : 4 * w ^ 2 * (1 - w) ≤ 16 / 27 := by
  nlinarith [mul_nonneg (sq_nonneg (w - 2 / 3)) (by linarith : (0 : ℝ) ≤ w + 1 / 3)]

/-! ### Section 2.3: estimates `offdiag_p` and `offdiag_bound` -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 4000000 in
/-- **(offdiag_p)**: `|P(1+2p) - D(1+2p)| ≤ 8 e^{5R} ((3/2)^n/|C|) (1 + (2λ/3 - 1)p)^n`, `R = tn`. -/
theorem comparison_paper {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) (hne : C.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |Wpoly C t (1 + 2 * p) - Dpoly C t (1 + 2 * p)| ≤
      8 * Real.exp (5 * t * Fintype.card ι) * ((3 / 2 : ℝ) ^ Fintype.card ι / C.card) *
        (1 + (lam / (3 / 2) - 1) * p) ^ Fintype.card ι := by
  set n := Fintype.card ι with hn
  have hMpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  rw [W_sub_D_restrictedM]
  set Λ := lam with hΛ
  have hwt : ∀ ω : ι → Option (Fin 3), 0 ≤ ∏ i, wtM p (ω i) := by
    intro ω
    refine Finset.prod_nonneg (fun i _ => ?_)
    cases ω i with
    | none => simp only [wtM]; linarith
    | some _ => simp only [wtM]; linarith
  have hsum : |∑ ω : ι → Option (Fin 3), (∏ i, wtM p (ω i)) * PsiM C t ω| ≤
      8 * Real.exp (5 * t * n) * (p * Λ + 3 / 2 * (1 - p)) ^ n := by
    calc |∑ ω : ι → Option (Fin 3), (∏ i, wtM p (ω i)) * PsiM C t ω|
        ≤ ∑ ω : ι → Option (Fin 3), (∏ i, wtM p (ω i)) *
            (8 * Real.exp (5 * t * n) * (bfac ω * Λ ^ (markedM ω).card)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun ω _ => ?_))
          rw [abs_mul, abs_of_nonneg (hwt ω)]
          exact mul_le_mul_of_nonneg_left (PsiM_bound hC ht ω) (hwt ω)
      _ = 8 * Real.exp (5 * t * n) * ∑ ω : ι → Option (Fin 3),
            (∏ i, wtM p (ω i)) * (bfac ω * Λ ^ (markedM ω).card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun ω _ => by ring)
      _ = 8 * Real.exp (5 * t * n) * (p * Λ + 3 / 2 * (1 - p)) ^ n := by
          rw [avg_restriction]
  have hfac : (p * Λ + 3 / 2 * (1 - p)) ^ n = (3 / 2 : ℝ) ^ n * (1 + (Λ / (3 / 2) - 1) * p) ^ n := by
    rw [← mul_pow]; congr 1; ring
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / C.card)]
  calc 1 / (C.card : ℝ) * |∑ ω : ι → Option (Fin 3), (∏ i, wtM p (ω i)) * PsiM C t ω|
      ≤ 1 / (C.card : ℝ) * (8 * Real.exp (5 * t * n) * (p * Λ + 3 / 2 * (1 - p)) ^ n) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by rw [hfac]; field_simp

set_option maxHeartbeats 4000000 in
/-- **(offdiag_bound)** with the constants of the explicit section: `c₀ = 0.0079`, valid for
`0 < u ≤ 0.0004 = 2Lτ`: `e^{-nu/4} |P(e^u) - D(e^u)| ≤ 8 ((3/2)^n/|C|) exp(5tn - 0.0079 nu)`.
Here `a = λ/3 - 1/2 ≤ 0.242` and `ln(1 + a(e^u - 1)) ≤ a(u + u²)`. -/
theorem comparison_exp {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) (hne : C.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2500) :
    Real.exp (-(u * Fintype.card ι / 4)) * |Wpoly C t (Real.exp u) - Dpoly C t (Real.exp u)| ≤
      8 * ((3 / 2 : ℝ) ^ Fintype.card ι / C.card) *
        Real.exp (5 * t * Fintype.card ι - 79 / 10000 * (u * Fintype.card ι)) := by
  set n := Fintype.card ι with hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hMpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have hu1' : |u| ≤ 1 := by rw [abs_of_pos hu0]; linarith
  have hexpu := exp_le_one_add_sq hu1'
  have hexpu' := Real.add_one_le_exp u
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (Real.exp u - 1) / 2 := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; linarith
  have hp1 : p ≤ 1 := by rw [hp]; nlinarith
  have hs : Real.exp u = 1 + 2 * p := by rw [hp]; ring
  have h12 := comparison_paper hC hne ht hp0 hp1
  rw [← hs] at h12
  set c := lam / (3 / 2) - 1 with hc
  have hc0 : 0 ≤ c := by
    have := lam_ge; rw [hc]; rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num)]; linarith
  have hc1 : c ≤ 484 / 1000 := by
    have := lam_le; rw [hc, sub_le_iff_le_add, div_le_iff₀ (by norm_num)]; linarith
  have hbase : (1 + c * p) ^ n ≤ Real.exp (n * (c * p)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (c * p)]) n
  have hkey : n * (c * p) - u * n / 4 ≤ -(79 / 10000 * (u * n)) := by
    have h1 : c * p ≤ 484 / 1000 * ((u + u ^ 2) / 2) := by
      have : p ≤ (u + u ^ 2) / 2 := by rw [hp]; linarith
      exact mul_le_mul hc1 this hp0 (by norm_num)
    have h2 : 484 / 1000 * ((u + u ^ 2) / 2) - u / 4 ≤ -(79 / 10000 * u) := by nlinarith
    nlinarith
  have hB0 : 0 ≤ (3 / 2 : ℝ) ^ n / C.card := by positivity
  calc Real.exp (-(u * n / 4)) * |Wpoly C t (Real.exp u) - Dpoly C t (Real.exp u)|
      ≤ Real.exp (-(u * n / 4)) * (8 * Real.exp (5 * t * n) * ((3 / 2 : ℝ) ^ n / C.card) *
          (1 + c * p) ^ n) := mul_le_mul_of_nonneg_left h12 (Real.exp_pos _).le
    _ ≤ Real.exp (-(u * n / 4)) * (8 * Real.exp (5 * t * n) * ((3 / 2 : ℝ) ^ n / C.card) *
          Real.exp (n * (c * p))) := by gcongr
    _ = 8 * ((3 / 2 : ℝ) ^ n / C.card) * Real.exp (5 * t * n + (n * (c * p) - u * n / 4)) := by
        rw [Real.exp_add, Real.exp_sub, Real.exp_neg]; field_simp
    _ ≤ 8 * ((3 / 2 : ℝ) ^ n / C.card) * Real.exp (5 * t * n - 79 / 10000 * (u * n)) := by
        gcongr; linarith

/-! ### The diagonal: `D_exact` and `evaluation_identity` -/

lemma LC_nonneg (C : Finset (ι → Fin 3)) (t : ℝ) : 0 ≤ LC C t := by
  unfold LC
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => by positivity)))

/-- **(D_exact)**: `e^{-nv/4} D(e^v) ≤ 2 exp(n [v²/16 + w²/8])` with
`w = 2t + ln((1+e^v)/2) = 2t + v/2 + ln cosh(v/2)`, provided `w ≥ 0`. -/
lemma diag_moment {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) (t v : ℝ)
    (hτ : 0 ≤ 2 * t + Real.log ((1 + Real.exp v) / 2)) :
    Dpoly C t (Real.exp v) * Real.exp (-(v * Fintype.card ι / 4)) ≤
      2 * Real.exp (Fintype.card ι *
        (v ^ 2 / 16 + (2 * t + Real.log ((1 + Real.exp v) / 2)) ^ 2 / 8)) := by
  set n := Fintype.card ι
  set A := Real.log ((1 + Real.exp v) / 2) with hA
  have hc : 0 < (1 + Real.exp v) / 2 := by positivity
  have hexpA : Real.exp A = (1 + Real.exp v) / 2 := Real.exp_log hc
  have hD : Dpoly C t (Real.exp v) = Real.exp (A * n / 2) * LC C (2 * t + A) := by
    rw [D_eq]
    unfold LC
    rw [mul_left_comm (Real.exp (A * n / 2))]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← hexpA, ← Real.exp_nat_mul]
    have e : 2 * t * ((hammingDist x y : ℝ) - n / 2) + hammingDist x y * A =
        A * n / 2 + (2 * t + A) * (hammingDist x y - n / 2) := by ring
    calc Real.exp (2 * t * ((hammingDist x y : ℝ) - n / 2)) * (1 / 2 : ℝ) ^ hammingDist x y *
          Real.exp (hammingDist x y * A)
        = (1 / 2 : ℝ) ^ hammingDist x y *
            Real.exp (2 * t * ((hammingDist x y : ℝ) - n / 2) + hammingDist x y * A) := by
          rw [Real.exp_add]; ring
      _ = _ := by rw [e, Real.exp_add]; ring
  have hcosh : A - v / 2 ≤ v ^ 2 / 8 := by
    have h1 : Real.exp (A - v / 2) = Real.cosh (v / 2) := by
      rw [Real.exp_sub, hexpA, ← cosh_half_eq v, Real.exp_neg, div_eq_mul_inv]
      ring
    have h2 := Real.cosh_le_exp_half_sq (v / 2)
    rw [← h1] at h2
    have h3 := Real.exp_le_exp.1 h2
    linarith
  rw [hD]
  have hL := LC_le hC hτ
  calc Real.exp (A * n / 2) * LC C (2 * t + A) * Real.exp (-(v * n / 4))
      = Real.exp (n * ((A - v / 2) / 2)) * LC C (2 * t + A) := by
        rw [mul_comm _ (Real.exp _), ← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (n * (v ^ 2 / 16)) * (2 * Real.exp (n * (2 * t + A) ^ 2 / 8)) := by
        refine mul_le_mul ?_ hL (LC_nonneg C _) (Real.exp_pos _).le
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
    _ = 2 * Real.exp (n * (v ^ 2 / 16 + (2 * t + A) ^ 2 / 8)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- **(evaluation_identity)**: `∑_j [s^j]G · e^{Lk(j/n - 1/4)} = e^{-Lk/4} G(e^{Lk/n})`
(written with `c = Lk/n`). -/
lemma sum_exp_x (f : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (c : ℝ) :
    ∑ j ∈ range (n + 1), f j * Real.exp (c * n * ((j : ℝ) / n - 1 / 4)) =
      (∑ j ∈ range (n + 1), f j * Real.exp c ^ j) * Real.exp (-(c * n / 4)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← Real.exp_nat_mul, mul_assoc (f j) (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  field_simp
  ring

/-! ### Section 2.4: the test polynomial -/

/-- **(Q_upper)**: for every real `y` (i.e. `z = e^y > 0`) and `L ≥ 2`,
`Q(z) ≤ (16/27)^{2R/L} z^{-4R/L} + (16/27)^R z^{4R}`. -/
theorem Qtest_two_point {R : ℕ} (hR : 1 ≤ R) {L : ℝ} (hL : 2 ≤ L) (y : ℝ) :
    Qtest R (Real.exp y) ≤
      Real.exp (2 * R * Real.log (16 / 27) / L - 4 * R * y / L) +
        Real.exp (R * Real.log (16 / 27) + 4 * R * y) := by
  set z := Real.exp y with hz
  have hz0 : 0 < z := Real.exp_pos y
  have hQ := Qtest_le hR hz0.le
  set lq := Real.log (16 / 27) with hlq
  have hexpq : Real.exp lq = 16 / 27 := Real.exp_log (by norm_num)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hL0 : (0 : ℝ) < L := by linarith
  rcases le_or_gt y 0 with hy | hy
  · -- `0 < z ≤ 1`: `z^{2R} Q(z) ≤ (16/27)^R` and `Q(z) ≤ 1`
    have hz1 : z ≤ 1 := by rw [hz]; exact Real.exp_le_one_iff.2 hy
    have hmax : max 1 z = 1 := max_eq_left hz1
    have habs : |1 - z| = 1 - z := abs_of_nonneg (by linarith)
    rw [hmax, habs, mul_one] at hQ
    set X := R * lq - 2 * R * y with hX
    have hQX : Qtest R z ≤ Real.exp X := by
      refine hQ.trans ?_
      have e : Real.exp X = (16 / 27 / z ^ 2) ^ R := by
        rw [hX, show R * lq - 2 * R * y = R * (lq - 2 * y) by ring, Real.exp_nat_mul,
          Real.exp_sub, hexpq, show 2 * y = y + y by ring, Real.exp_add, ← hz, ← sq]
      rw [e]
      apply pow_le_pow_left₀ (by linarith)
      rw [le_div_iff₀ (by positivity)]
      have := four_sq_mul_le hz0.le
      nlinarith
    have hQ1 := Qtest_le_one hR hz0.le hz1
    -- `Q = (z^{2R}Q)^{2/L} Q^{1-2/L} ≤ ((16/27)^R z^{-2R})^{2/L}`
    have hfirst : Qtest R z ≤ Real.exp (2 * X / L) := by
      rcases le_or_gt X 0 with hX0 | hX0
      · refine hQX.trans (Real.exp_le_exp.2 ?_)
        rw [le_div_iff₀ hL0]
        nlinarith
      · exact hQ1.trans (Real.one_le_exp (by positivity))
    have e2 : 2 * X / L = 2 * R * lq / L - 4 * R * y / L := by
      rw [hX]; field_simp; ring
    rw [← e2]
    linarith [Real.exp_pos (R * lq + 4 * R * y)]
  · -- `z ≥ 1`: `z^{-4R} Q(z) ≤ (16/27)^R`
    have hz1 : 1 ≤ z := by rw [hz]; exact Real.one_le_exp hy.le
    have hmax : max 1 z = z := max_eq_right hz1
    have habs : |1 - z| = z - 1 := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    rw [hmax, habs] at hQ
    have hsecond : Qtest R z ≤ Real.exp (R * lq + 4 * R * y) := by
      refine hQ.trans ?_
      have e : Real.exp (R * lq + 4 * R * y) = (16 / 27 * z ^ 4) ^ R := by
        rw [show R * lq + 4 * R * y = R * (lq + 4 * y) by ring, Real.exp_nat_mul, Real.exp_add,
          hexpq, show 4 * y = (4 : ℕ) * y by norm_num, Real.exp_nat_mul]
      rw [e]
      apply pow_le_pow_left₀ (by nlinarith)
      have h3 : 0 ≤ (16 / 27 : ℝ) * z ^ 3 - 4 * z + 4 := by
        nlinarith [mul_nonneg (sq_nonneg (z - 3 / 2)) (by linarith : (0 : ℝ) ≤ z + 3)]
      nlinarith
    linarith [Real.exp_pos (2 * R * lq / L - 4 * R * y / L)]

/-! ### The two evaluations of `D` used in `diag_functional` -/

/-- `B(v) = ln((1+e^v)/2) ≤ v/2 + v²/8` (from `(1+e^v)/2 = e^{v/2} cosh(v/2)`). -/
lemma logB_le (v : ℝ) : Real.log ((1 + Real.exp v) / 2) ≤ v / 2 + v ^ 2 / 8 := by
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  have h := Real.cosh_le_exp_half_sq (v / 2)
  have e : (v / 2) ^ 2 / 2 = v ^ 2 / 8 := by ring
  rw [e] at h
  have h2 : Real.exp (v / 2) * Real.cosh (v / 2) = (1 + Real.exp v) / 2 := by
    rw [Real.cosh_eq, show -(v / 2) = v / 2 - v by ring, Real.exp_sub,
      show Real.exp v = Real.exp (v / 2) * Real.exp (v / 2) by rw [← Real.exp_add]; ring_nf]
    field_simp
    ring
  rw [← h2]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- `(D_exact)` at `v = -4t`: `e^{nt} D(e^{-4t}) ≤ 2 exp((3/2) n t²)`. -/
lemma diag_neg {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) {t : ℝ} (ht : 0 ≤ t) :
    Dpoly C t (Real.exp (-4 * t)) * Real.exp (-(-4 * t * Fintype.card ι / 4)) ≤
      2 * Real.exp (3 / 2 * (Fintype.card ι * t ^ 2)) := by
  have hB1 : Real.log ((1 + Real.exp (-4 * t)) / 2) ≤ 0 := by
    apply Real.log_nonpos (by positivity)
    have := Real.exp_le_one_iff.2 (by linarith : -4 * t ≤ 0)
    linarith
  have hB2 : -2 * t ≤ Real.log ((1 + Real.exp (-4 * t)) / 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have e : Real.exp (-4 * t) = Real.exp (-2 * t) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [e]
    nlinarith [sq_nonneg (Real.exp (-2 * t) - 1)]
  have hτ : 0 ≤ 2 * t + Real.log ((1 + Real.exp (-4 * t)) / 2) := by linarith
  refine (diag_moment hC t (-4 * t) hτ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.2
  have hsq : (2 * t + Real.log ((1 + Real.exp (-4 * t)) / 2)) ^ 2 ≤ (2 * t) ^ 2 :=
    pow_le_pow_left₀ hτ (by linarith) 2
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  nlinarith

/-- `(D_exact)` at `v ≥ 0`: `e^{-nv/4} D(e^v) ≤ 2 exp(n (v²/16 + (2t + v/2 + v²/8)²/8))`. -/
lemma diag_pos {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) {t : ℝ} (ht : 0 ≤ t)
    {v : ℝ} (hv : 0 ≤ v) :
    Dpoly C t (Real.exp v) * Real.exp (-(v * Fintype.card ι / 4)) ≤
      2 * Real.exp (Fintype.card ι * (v ^ 2 / 16 + (2 * t + v / 2 + v ^ 2 / 8) ^ 2 / 8)) := by
  have hB1 : 0 ≤ Real.log ((1 + Real.exp v) / 2) := by
    apply Real.log_nonneg
    have := Real.one_le_exp hv
    linarith
  have hB2 := logB_le v
  have hτ : 0 ≤ 2 * t + Real.log ((1 + Real.exp v) / 2) := by linarith
  refine (diag_moment hC t v hτ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.2
  have hsq : (2 * t + Real.log ((1 + Real.exp v) / 2)) ^ 2 ≤ (2 * t + v / 2 + v ^ 2 / 8) ^ 2 :=
    pow_le_pow_left₀ hτ (by linarith) 2
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  apply mul_le_mul_of_nonneg_left _ hn
  linarith

end Trifferent
