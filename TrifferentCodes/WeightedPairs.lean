module

public import TrifferentCodes.Binary

@[expose] public section

/-!
# Section 2.1: random selection of codewords

* `LC C t = A(t) = (1/M) ∑_{x ≠ y} 2^{-d(x,y)} e^{t(d(x,y) - n/2)}` — the sum appearing in `centred_distance`;
* `sum_weight_le`, `LC_le`: the upper bound in `centred_distance`, `A(t) ≤ 2 cosh(t/2)^n ≤ 2 e^{nt²/8}`;
* `LC_ge`: the lower bound in `centred_distance`, `A(t) ≥ μ cosh(t/2)^n - e^{-nt/2} ≥ μ - e^{-nt/2}` for
  `0 ≤ t ≤ ln 2`;
* `sum_pair_weight_le`: the count of pairs with identical projections behind `holder_distance`: over ordered pairs,
  `∑_{y ≠ z} u^{d(y,z)} (1-u)^{m-d(y,z)} ≤ 2` for `0 ≤ u ≤ 1/3`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Finset

namespace Trifferent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `L_C(t)`, equation (4.1) (ordered pairs). -/
noncomputable def LC (C : Finset (ι → Fin 3)) (t : ℝ) : ℝ :=
  (1 / (C.card : ℝ)) * ∑ x ∈ C, ∑ y ∈ C.erase x,
    (1 / 2 : ℝ) ^ hammingDist x y * Real.exp (t * (hammingDist x y - Fintype.card ι / 2))

lemma half_pow_mul_exp (t : ℝ) (d n : ℕ) :
    (1 / 2 : ℝ) ^ d * Real.exp (t * (d - n / 2)) =
      (Real.exp t / 2) ^ d * Real.exp (-(t * n / 2)) := by
  rw [div_pow, div_pow, one_pow, ← Real.exp_nat_mul,
    show t * ((d : ℝ) - n / 2) = d * t + -(t * n / 2) by ring, Real.exp_add]
  ring

lemma cosh_half_eq (t : ℝ) :
    (1 + 2 * (Real.exp t / 2)) / 2 * Real.exp (-(t / 2)) = Real.cosh (t / 2) := by
  rw [Real.cosh_eq]
  have h : Real.exp t * Real.exp (-(t / 2)) = Real.exp (t / 2) := by
    rw [← Real.exp_add]; ring_nf
  calc (1 + 2 * (Real.exp t / 2)) / 2 * Real.exp (-(t / 2))
      = (Real.exp (-(t / 2)) + Real.exp t * Real.exp (-(t / 2))) / 2 := by ring
    _ = _ := by rw [h]; ring

/-- **Upper bound in `centred_distance`.** For `t ≥ 0`,
`∑_{y ∈ C} 2^{-d(v,y)} e^{t(d(v,y) - n/2)} ≤ 2 cosh(t/2)^n ≤ 2 e^{n t²/8}`. -/
theorem sum_weight_le {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) (v : ι → Fin 3)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ y ∈ C, (1 / 2 : ℝ) ^ hammingDist v y *
        Real.exp (t * (hammingDist v y - Fintype.card ι / 2)) ≤
      2 * Real.exp (Fintype.card ι * t ^ 2 / 8) := by
  set n := Fintype.card ι
  have hz : 1 / 2 ≤ Real.exp t / 2 := by
    have := Real.one_le_exp ht; linarith
  have h1 := sum_pow_dist_le hC v hz
  simp_rw [half_pow_mul_exp]
  rw [← Finset.sum_mul]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hcosh := cosh_half_eq t
  have hc : Real.cosh (t / 2) ≤ Real.exp ((t / 2) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
  have hc0 : 0 ≤ Real.cosh (t / 2) := (Real.cosh_pos _).le
  calc (∑ y ∈ C, (Real.exp t / 2) ^ hammingDist v y) * Real.exp (-(t * n / 2))
      ≤ (2 * (1 + 2 * (Real.exp t / 2)) ^ n / 2 ^ n) * Real.exp (-(t * n / 2)) := by
        gcongr
        rw [le_div_iff₀ h2]
        linarith
    _ = 2 * ((1 + 2 * (Real.exp t / 2)) / 2 * Real.exp (-(t / 2))) ^ n := by
        rw [mul_pow, div_pow, ← Real.exp_nat_mul]
        rw [show (n : ℝ) * -(t / 2) = -(t * n / 2) by ring]
        ring
    _ = 2 * Real.cosh (t / 2) ^ n := by rw [hcosh]
    _ ≤ 2 * Real.exp ((t / 2) ^ 2 / 2) ^ n := by gcongr
    _ = 2 * Real.exp (n * t ^ 2 / 8) := by
        rw [← Real.exp_nat_mul]; ring_nf

/-- **Upper bound in `centred_distance` for `A(t)`.** -/
theorem LC_le {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) {t : ℝ} (ht : 0 ≤ t) :
    LC C t ≤ 2 * Real.exp (Fintype.card ι * t ^ 2 / 8) := by
  unfold LC
  rcases Nat.eq_zero_or_pos C.card with h0 | hpos
  · rw [h0]; simp; positivity
  have hM : (0 : ℝ) < C.card := by exact_mod_cast hpos
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hM]
  calc ∑ x ∈ C, ∑ y ∈ C.erase x, (1 / 2 : ℝ) ^ hammingDist x y *
        Real.exp (t * (hammingDist x y - Fintype.card ι / 2))
      ≤ ∑ x ∈ C, 2 * Real.exp (Fintype.card ι * t ^ 2 / 8) := by
        refine Finset.sum_le_sum (fun x _ => le_trans ?_ (sum_weight_le hC x ht))
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun y _ _ => by positivity)
    _ = 2 * Real.exp (Fintype.card ι * t ^ 2 / 8) * C.card := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Pairs agreeing on `T`: `|C|² ≤ 3^{|T|} · #{(x,y) ∈ C² : x|_T = y|_T}` (Cauchy–Schwarz). -/
lemma card_sq_le_pairs (C : Finset (ι → Fin 3)) (T : Finset ι) :
    (C.card : ℝ) ^ 2 ≤ 3 ^ T.card *
      ∑ x ∈ C, ∑ y ∈ C, (if restrictTo T x = restrictTo T y then (1 : ℝ) else 0) := by
  set M : (T → Fin 3) → ℕ := fun b => (C.filter (fun y => restrictTo T y = b)).card with hMdef
  have hsum : ∑ x ∈ C, ∑ y ∈ C, (if restrictTo T x = restrictTo T y then (1 : ℝ) else 0) =
      ∑ b ∈ C.image (restrictTo T), (M b : ℝ) * M b := by
    have h1 : ∀ x ∈ C, ∑ y ∈ C, (if restrictTo T x = restrictTo T y then (1 : ℝ) else 0) =
        (M (restrictTo T x) : ℝ) := by
      intro x _
      rw [Finset.sum_boole, hMdef]
      simp only
      congr 2
      ext y
      simp [eq_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comp (fun b => (M b : ℝ))]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp [hMdef, nsmul_eq_mul]
  have hsumM : ∑ b ∈ C.image (restrictTo T), (M b : ℝ) = C.card := by
    have := Finset.card_eq_sum_card_image (restrictTo T) C
    exact_mod_cast this.symm
  have himg : ((C.image (restrictTo T)).card : ℝ) ≤ 3 ^ T.card := by
    have : (C.image (restrictTo T)).card ≤ 3 ^ T.card := by
      calc (C.image (restrictTo T)).card ≤ Fintype.card (T → Fin 3) := Finset.card_le_univ _
        _ = 3 ^ T.card := by rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    exact_mod_cast this
  rw [hsum, ← hsumM]
  calc (∑ b ∈ C.image (restrictTo T), (M b : ℝ)) ^ 2
      ≤ (C.image (restrictTo T)).card * ∑ b ∈ C.image (restrictTo T), (M b : ℝ) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ 3 ^ T.card * ∑ b ∈ C.image (restrictTo T), (M b : ℝ) * M b := by
        simp only [sq]
        gcongr

/-- `z^{d(x,y)} = ∑_T (1-z)^{|T|} z^{n-|T|} [x|_T = y|_T]`. -/
lemma pow_dist_expand (z : ℝ) (x y : ι → Fin 3) :
    z ^ hammingDist x y = ∑ T : Finset ι, (1 - z) ^ T.card * z ^ (Tᶜ).card *
      (if restrictTo T x = restrictTo T y then (1 : ℝ) else 0) := by
  have h1 : z ^ hammingDist x y = ∏ i, ((1 - z) * (if x i = y i then 1 else 0) + z) := by
    have : ∀ i, ((1 - z) * (if x i = y i then 1 else 0) + z) = if x i = y i then 1 else z := by
      intro i; split_ifs <;> ring
    simp_rw [this]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    unfold hammingDist
    congr 1
  rw [h1, Fintype.prod_add]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const]
  have : ∏ i ∈ T, (if x i = y i then (1 : ℝ) else 0) =
      if restrictTo T x = restrictTo T y then 1 else 0 := by
    by_cases h : restrictTo T x = restrictTo T y
    · rw [if_pos h]
      exact Finset.prod_eq_one (fun i hi => if_pos (congrFun h ⟨i, hi⟩))
    · rw [if_neg h]
      have : ∃ i ∈ T, x i ≠ y i := by
        by_contra hall
        push_neg at hall
        exact h (funext fun i => hall i.1 i.2)
      obtain ⟨i, hi, hne⟩ := this
      exact Finset.prod_eq_zero hi (if_neg hne)
  rw [this]
  ring

/-- `∑_{x,y ∈ C} z^{d(x,y)} ≥ M² ((1+2z)/3)^n` for `0 ≤ z ≤ 1`. (This replaces the
positive-semidefiniteness argument for the lower bound in `centred_distance`.) -/
theorem sum_pow_dist_ge (C : Finset (ι → Fin 3)) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (C.card : ℝ) ^ 2 * ((1 + 2 * z) / 3) ^ Fintype.card ι ≤
      ∑ x ∈ C, ∑ y ∈ C, z ^ hammingDist x y := by
  have hz' : 0 ≤ 1 - z := by linarith
  calc (C.card : ℝ) ^ 2 * ((1 + 2 * z) / 3) ^ Fintype.card ι
      = ∑ T : Finset ι, (1 - z) ^ T.card * z ^ (Tᶜ).card * ((C.card : ℝ) ^ 2 / 3 ^ T.card) := by
        have : ((1 + 2 * z) / 3) ^ Fintype.card ι = ∏ _i : ι, ((1 - z) / 3 + z) := by
          rw [Finset.prod_const, Finset.card_univ]; ring
        rw [this, Fintype.prod_add, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T _ => ?_)
        rw [Finset.prod_const, Finset.prod_const, div_pow]
        ring
    _ ≤ ∑ T : Finset ι, (1 - z) ^ T.card * z ^ (Tᶜ).card *
          ∑ x ∈ C, ∑ y ∈ C, (if restrictTo T x = restrictTo T y then (1 : ℝ) else 0) := by
        gcongr with T
        rw [div_le_iff₀ (by positivity)]
        have := card_sq_le_pairs C T
        linarith
    _ = ∑ x ∈ C, ∑ y ∈ C, z ^ hammingDist x y := by
        simp_rw [pow_dist_expand z, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]

lemma sum_erase_eq_sub {C : Finset (ι → Fin 3)} (f : (ι → Fin 3) → (ι → Fin 3) → ℝ)
    (hf : ∀ x, f x x = 1) :
    ∑ x ∈ C, ∑ y ∈ C.erase x, f x y = ∑ x ∈ C, ∑ y ∈ C, f x y - C.card := by
  have : ∀ x ∈ C, ∑ y ∈ C, f x y = ∑ y ∈ C.erase x, f x y + 1 := by
    intro x hx
    rw [← Finset.add_sum_erase C _ hx, hf, add_comm]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- **Lower bound in `centred_distance`.** For `0 ≤ t ≤ ln 2`,
`L_C(t) ≥ M (2/3)^n cosh(t/2)^n - e^{-tn/2} ≥ M (2/3)^n - e^{-tn/2}`. -/
theorem LC_ge {C : Finset (ι → Fin 3)} (hne : C.Nonempty) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ Real.log 2) :
    C.card * (2 / 3 : ℝ) ^ Fintype.card ι - Real.exp (-(t * Fintype.card ι / 2)) ≤ LC C t := by
  set n := Fintype.card ι
  set z := Real.exp t / 2 with hzdef
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 := by
    have := Real.exp_le_exp.2 ht1
    rw [Real.exp_log two_pos] at this
    rw [hzdef]; linarith
  have hM : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have h1 := sum_pow_dist_ge C hz0 hz1
  have h2 := sum_erase_eq_sub (C := C) (fun x y => z ^ hammingDist x y)
    (fun x => by simp [hammingDist_self])
  have hE : 0 < Real.exp (-(t * n / 2)) := Real.exp_pos _
  have hcosh : (1 + 2 * z) / 3 * Real.exp (-(t / 2)) = 2 / 3 * Real.cosh (t / 2) := by
    rw [← cosh_half_eq t, hzdef]; ring
  have hge : (2 / 3 : ℝ) ^ n ≤ ((1 + 2 * z) / 3) ^ n * Real.exp (-(t * n / 2)) := by
    rw [show Real.exp (-(t * n / 2)) = Real.exp (-(t / 2)) ^ n by
      rw [← Real.exp_nat_mul]; ring_nf, ← mul_pow, hcosh]
    gcongr
    have : 1 ≤ Real.cosh (t / 2) := by
      rw [Real.cosh_eq]; linarith [Real.add_one_le_exp (t / 2), Real.add_one_le_exp (-(t / 2))]
    linarith
  have hLC : LC C t = (1 / (C.card : ℝ)) *
      ((∑ x ∈ C, ∑ y ∈ C, z ^ hammingDist x y - C.card) * Real.exp (-(t * n / 2))) := by
    unfold LC
    simp_rw [half_pow_mul_exp]
    rw [← h2, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    rfl
  rw [hLC, div_mul_eq_mul_div, one_mul, le_div_iff₀ hM]
  have k1 := mul_le_mul_of_nonneg_right h1 hE.le
  have k2 := mul_le_mul_of_nonneg_left hge (sq_nonneg (C.card : ℝ))
  nlinarith

/-! ### Counting pairs with identical projections -/

/-- The qualifying predicate of the random selection behind `holder_distance`: at coordinates with
`ω i = none` (not retained) the pair agrees; at retained coordinates (`ω i = some ℓ`) both
words avoid the excluded letter `ℓ`. -/
def Qual (ω : ι → Option (Fin 3)) (x y : ι → Fin 3) : Prop :=
  ∀ i, (ω i = none → x i = y i) ∧ (∀ ℓ, ω i = some ℓ → x i ≠ ℓ ∧ y i ≠ ℓ)

instance (ω : ι → Option (Fin 3)) (x y : ι → Fin 3) : Decidable (Qual ω x y) := by
  unfold Qual; infer_instance

/-- At most one unordered (two ordered) pair qualifies: a third surviving word would have
no rainbow coordinate with such a pair. -/
lemma qual_card_le_two {C : Finset (ι → Fin 3)} (hC : IsTrifferent C)
    (ω : ι → Option (Fin 3)) :
    ((C ×ˢ C).filter (fun xy => xy.1 ≠ xy.2 ∧ Qual ω xy.1 xy.2)).card ≤ 2 := by
  set P := (C ×ˢ C).filter (fun xy => xy.1 ≠ xy.2 ∧ Qual ω xy.1 xy.2) with hP
  rcases P.eq_empty_or_nonempty with h | ⟨xy, hxy⟩
  · rw [h]; simp
  have hxy' := hxy
  simp only [hP, Finset.mem_filter, Finset.mem_product] at hxy'
  obtain ⟨⟨hx, hy⟩, hne, hq⟩ := hxy'
  have surv : ∀ w, ∀ w', Qual ω w w' → ∀ i ℓ, ω i = some ℓ → w i ≠ ℓ :=
    fun w w' h i ℓ he => ((h i).2 ℓ he).1
  have surv' : ∀ w, ∀ w', Qual ω w w' → ∀ i ℓ, ω i = some ℓ → w' i ≠ ℓ :=
    fun w w' h i ℓ he => ((h i).2 ℓ he).2
  have mem2 : ∀ w ∈ C, (∀ i ℓ, ω i = some ℓ → w i ≠ ℓ) → w = xy.1 ∨ w = xy.2 := by
    intro w hw sw
    by_contra hcon
    push_neg at hcon
    obtain ⟨i, hi, h1, -, -⟩ := rainbow_free hC ω hx hy hw hne (Ne.symm hcon.1)
      (Ne.symm hcon.2) (surv _ _ hq) (surv' _ _ hq) sw
    exact h1 ((hq i).1 hi)
  have hsub : P ⊆ {xy, (xy.2, xy.1)} := by
    intro ab hab
    simp only [hP, Finset.mem_filter, Finset.mem_product] at hab
    obtain ⟨⟨ha, hb⟩, hne', hq'⟩ := hab
    rcases mem2 _ ha (surv _ _ hq') with h1 | h1 <;>
    rcases mem2 _ hb (surv' _ _ hq') with h2 | h2
    · exact absurd (h1.trans h2.symm) hne'
    · simp [Finset.mem_insert, Prod.ext_iff, h1, h2]
    · simp [Finset.mem_insert, Prod.ext_iff, h1, h2]
    · exact absurd (h1.trans h2.symm) hne'
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Weights of the random selection behind `holder_distance`: not retained with weight `1 - 3u`,
retained with excluded letter `ℓ` with weight `u`. -/
noncomputable def wtR (u : ℝ) : Option (Fin 3) → ℝ
  | none => 1 - 3 * u
  | some _ => u

lemma qual_indicator (ω : ι → Option (Fin 3)) (x y : ι → Fin 3) :
    (if Qual ω x y then (1 : ℝ) else 0) = ∏ i, (match ω i with
      | none => if x i = y i then (1 : ℝ) else 0
      | some ℓ => if x i ≠ ℓ ∧ y i ≠ ℓ then 1 else 0) := by
  by_cases h : Qual ω x y
  · rw [if_pos h]
    refine (Finset.prod_eq_one (fun i _ => ?_)).symm
    cases hω : ω i with
    | none => simp [(h i).1 hω]
    | some ℓ => simp [((h i).2 ℓ hω).1, ((h i).2 ℓ hω).2]
  · rw [if_neg h]
    simp only [Qual, not_forall] at h
    obtain ⟨i, hi⟩ := h
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    cases hω : ω i with
    | none =>
      rw [hω] at hi
      have : ¬ x i = y i := fun hc => hi ⟨fun _ => hc, fun ℓ hℓ => absurd hℓ (by simp)⟩
      simp [this]
    | some ℓ =>
      rw [hω] at hi
      have : ¬ (x i ≠ ℓ ∧ y i ≠ ℓ) := fun hc =>
        hi ⟨fun h' => absurd h' (by simp), fun ℓ' hℓ' => by cases hℓ'; exact hc⟩
      simp only [this, if_false]

lemma local_qual_sum (u : ℝ) (a b : Fin 3) :
    (∑ o : Option (Fin 3), wtR u o * (match o with
      | none => if a = b then (1 : ℝ) else 0
      | some ℓ => if a ≠ ℓ ∧ b ≠ ℓ then 1 else 0)) = if a = b then 1 - u else u := by
  rw [Fintype.sum_option]
  fin_cases a <;> fin_cases b <;> simp [wtR, Fin.sum_univ_three] <;> try ring

lemma pairs_count (C : Finset (ι → Fin 3)) (P : (ι → Fin 3) → (ι → Fin 3) → Prop)
    [DecidableRel P] :
    ∑ x ∈ C, ∑ y ∈ C.erase x, (if P x y then (1 : ℝ) else 0) =
      ((C ×ˢ C).filter (fun xy => xy.1 ≠ xy.2 ∧ P xy.1 xy.2)).card := by
  have h1 : ∀ x ∈ C, ∑ y ∈ C.erase x, (if P x y then (1 : ℝ) else 0) =
      ∑ y ∈ C, (if x ≠ y ∧ P x y then (1 : ℝ) else 0) := by
    intro x hx
    rw [← Finset.sum_erase_add C _ hx]
    simp only [ne_eq, not_true_eq_false, false_and, if_false, add_zero]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    have : x ≠ y := Ne.symm (Finset.mem_erase.1 hy).1
    simp [this]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_product' (f := fun x y =>
    (if x ≠ y ∧ P x y then (1 : ℝ) else 0)), Finset.natCast_card_filter]

/-- **Pairs with identical projections**, over ordered pairs:
`∑_{x ≠ y} (1-u)^{n - d(x,y)} u^{d(x,y)} ≤ 2` for `0 ≤ u ≤ 1/3`. -/
theorem sum_pair_weight_le {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) :
    ∑ x ∈ C, ∑ y ∈ C.erase x,
      (1 - u) ^ (Fintype.card ι - hammingDist x y) * u ^ hammingDist x y ≤ 2 := by
  have hwt : ∀ o, 0 ≤ wtR u o := by
    intro o; cases o <;> simp [wtR] <;> linarith
  have hsumwt : ∑ o : Option (Fin 3), wtR u o = 1 := by
    rw [Fintype.sum_option]; simp [wtR, Fin.sum_univ_three]
  -- each pair weight is an average of the qualifying indicator
  have hpair : ∀ x y : ι → Fin 3,
      (1 - u) ^ (Fintype.card ι - hammingDist x y) * u ^ hammingDist x y =
        ∑ ω : ι → Option (Fin 3), (∏ i, wtR u (ω i)) * (if Qual ω x y then (1 : ℝ) else 0) := by
    intro x y
    simp_rw [qual_indicator, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i o => wtR u o * (match o with
      | none => if x i = y i then (1 : ℝ) else 0
      | some ℓ => if x i ≠ ℓ ∧ y i ≠ ℓ then 1 else 0))]
    simp_rw [local_qual_sum]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    rw [card_filter_eq_sub_hammingDist y x, hammingDist_comm]
  simp_rw [hpair]
  have hswap : ∑ x ∈ C, ∑ y ∈ C.erase x, ∑ ω : ι → Option (Fin 3),
      (∏ i, wtR u (ω i)) * (if Qual ω x y then (1 : ℝ) else 0) =
      ∑ ω : ι → Option (Fin 3), (∏ i, wtR u (ω i)) *
        ((C ×ˢ C).filter (fun xy => xy.1 ≠ xy.2 ∧ Qual ω xy.1 xy.2)).card := by
    calc ∑ x ∈ C, ∑ y ∈ C.erase x, ∑ ω : ι → Option (Fin 3),
          (∏ i, wtR u (ω i)) * (if Qual ω x y then (1 : ℝ) else 0)
        = ∑ x ∈ C, ∑ ω : ι → Option (Fin 3), ∑ y ∈ C.erase x,
          (∏ i, wtR u (ω i)) * (if Qual ω x y then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      _ = ∑ ω : ι → Option (Fin 3), ∑ x ∈ C, ∑ y ∈ C.erase x,
          (∏ i, wtR u (ω i)) * (if Qual ω x y then (1 : ℝ) else 0) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun ω _ => ?_)
          simp_rw [← Finset.mul_sum]
          congr 1
          exact pairs_count C (Qual ω)
  rw [hswap]
  have hall : ∑ ω : ι → Option (Fin 3), ∏ i, wtR u (ω i) = 1 := by
    have := Fintype.prod_sum (fun (_ : ι) (o : Option (Fin 3)) => wtR u o)
    rw [← this, hsumwt, Finset.prod_const_one]
  calc ∑ ω : ι → Option (Fin 3), (∏ i, wtR u (ω i)) *
        (((C ×ˢ C).filter (fun xy => xy.1 ≠ xy.2 ∧ Qual ω xy.1 xy.2)).card : ℝ)
      ≤ ∑ ω : ι → Option (Fin 3), (∏ i, wtR u (ω i)) * 2 := by
        refine Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg (fun i _ => hwt _)))
        exact_mod_cast qual_card_le_two hC ω
    _ = 2 := by rw [← Finset.sum_mul, hall, one_mul]

end Trifferent
