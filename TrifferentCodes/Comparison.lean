module

public import TrifferentCodes.Fourier
public import TrifferentCodes.WeightedParity

@[expose] public section

/-!
# Section 2.3: the random selection behind `offdiag_p`

We bound `f(1+2p)`, the sum over distinct triples, following the paper:

1. the table after `local_factor`, `(1-p) b β + p 2^{-[b'≠c]} (-1)^{[|{a,b',c}|=3]}`, writes each local
   factor as an average over a random restriction `ω : ι → Option (Fin 3)`: `ω i = none`
   (free, probability `p`) or `ω i = some e` (omit the letter `e`, probability `(1-p)/3`),
   see `Kloc_eq_sumM`;
2. for a fixed restriction, the product of local factors is `b^{n-m}` times the survival
   indicator times `2^{-d(y_I,z_I)} (-1)^{r(x_I,y_I,z_I)}` (`prod_psiM`);
3. the survivors project injectively onto a trifferent code on the free coordinates `I`;
   expanding `e^{t d(x,y)} e^{t d(x,z)}` as in `weight_expansion` (`exp_dist_expand`, `sum_optCoef_le`) and
   applying `sign_bound` bounds each restricted sum by `8 e^{5tn} b^{n-m} λ^m` (`PsiM_bound`): the
   coefficient sum of the expansion is `(1 + 3(e^t - 1))^{2n} ≤ e^{6tn}`, reduced to `e^{5tn}` by
   the factor `e^{-tn}` of the weight;
4. averaging over the restriction gives `b^n (1 + (λ/b - 1) p)^n` (`avg_restriction`); the
   resulting estimate `offdiag_p` is `comparison_paper` in `Elementary.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Finset

namespace Trifferent

/-! ### Expansion of `e^{t d(x,z)}` into products of one-word functions -/

noncomputable def optCoef (t : ℝ) : Option (Fin 3) → ℝ
  | none => 1
  | some _ => Real.exp t - 1

noncomputable def optF : Option (Fin 3) → Fin 3 → ℝ
  | none, _ => 1
  | some a, b => if b = a then 1 else 0

noncomputable def optG : Option (Fin 3) → Fin 3 → ℝ
  | none, _ => 1
  | some a, b => if b ≠ a then 1 else 0

lemma local_exp_expand (t : ℝ) (a b : Fin 3) :
    Real.exp (t * (if a ≠ b then 1 else 0)) =
      ∑ o : Option (Fin 3), optCoef t o * optF o a * optG o b := by
  rw [Fintype.sum_option]
  fin_cases a <;> fin_cases b <;> simp [optCoef, optF, optG, Fin.sum_univ_three]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma exp_dist_expand (t : ℝ) (x z : ι → Fin 3) :
    Real.exp (t * hammingDist x z) = ∑ τ : ι → Option (Fin 3),
      (∏ i, optCoef t (τ i)) * (∏ i, optF (τ i) (x i)) * (∏ i, optG (τ i) (z i)) := by
  have hd : (hammingDist x z : ℝ) = ∑ i, (if x i ≠ z i then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole]; rfl
  rw [hd, Finset.mul_sum, Real.exp_sum]
  simp_rw [local_exp_expand]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

lemma optCoef_nonneg {t : ℝ} (ht : 0 ≤ t) (o : Option (Fin 3)) : 0 ≤ optCoef t o := by
  cases o with
  | none => simp [optCoef]
  | some a => simp only [optCoef]; linarith [Real.one_le_exp ht]

lemma optF_mem (o : Option (Fin 3)) (a : Fin 3) : 0 ≤ optF o a ∧ optF o a ≤ 1 := by
  cases o with
  | none => simp [optF]
  | some c => simp only [optF]; split_ifs <;> norm_num

lemma optG_mem (o : Option (Fin 3)) (a : Fin 3) : 0 ≤ optG o a ∧ optG o a ≤ 1 := by
  cases o with
  | none => simp [optG]
  | some c => simp only [optG]; split_ifs <;> norm_num

lemma prod_mem_unit {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ ∏ i, f i ∧ ∏ i, f i ≤ 1 :=
  ⟨Finset.prod_nonneg (fun i _ => (hf i).1), Finset.prod_le_one₀ (fun i _ => (hf i).1)
    (fun i _ => (hf i).2)⟩

lemma sum_optCoef_le {t : ℝ} (ht : 0 ≤ t) :
    ∑ τ : ι → Option (Fin 3), ∏ i, optCoef t (τ i) ≤ Real.exp (3 * t * Fintype.card ι) := by
  rw [← Fintype.prod_sum (fun _ o => optCoef t o)]
  simp only [Finset.prod_const, Finset.card_univ]
  have hloc : ∑ o : Option (Fin 3), optCoef t o = 3 * Real.exp t - 2 := by
    rw [Fintype.sum_option]; simp [optCoef, Fin.sum_univ_three]; ring
  rw [hloc, show 3 * t * (Fintype.card ι : ℝ) = Fintype.card ι * (3 * t) by ring,
    Real.exp_nat_mul]
  have h1 : 3 * Real.exp t - 2 ≤ Real.exp (3 * t) := by
    have hs := Real.one_le_exp ht
    have : Real.exp (3 * t) = Real.exp t ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    nlinarith [sq_nonneg (Real.exp t - 1)]
  have h0 : 0 ≤ 3 * Real.exp t - 2 := by linarith [Real.one_le_exp ht]
  exact pow_le_pow_left₀ h0 h1 _

/-! ### Restrictions to a set of coordinates -/

/-- Hamming distance on a set of coordinates. -/
def dOn (I : Finset ι) (a b : ι → Fin 3) : ℕ := (I.filter (fun i => a i ≠ b i)).card

lemma hammingDist_restrictTo (I : Finset ι) (a b : ι → Fin 3) :
    hammingDist (restrictTo I a) (restrictTo I b) = dOn I a b := by
  unfold hammingDist dOn restrictTo
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j.2, hj⟩
  · rintro ⟨hi, hne⟩; exact ⟨⟨i, hi⟩, hne, rfl⟩


lemma rcount_restrictTo (I : Finset ι) (x y z : ι → Fin 3) :
    rcount (restrictTo I x) (restrictTo I y) (restrictTo I z) =
      (I.filter (fun i => x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i)).card := by
  unfold rcount restrictTo
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j.2, hj⟩
  · rintro ⟨hi, hne⟩; exact ⟨⟨i, hi⟩, hne, rfl⟩

/-- If at least three words survive an exclusion pattern, the projection onto the free
coordinates is injective on the survivors. -/
lemma survivors_injOn {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) (e : ι → Option (Fin 3))
    {I : Finset ι} (hI : ∀ i, e i = none → i ∈ I) (h3 : 2 < (C.filter (Survives e)).card) :
    Set.InjOn (restrictTo I) (C.filter (Survives e) : Set (ι → Fin 3)) := by
  set S := C.filter (Survives e) with hS
  intro x hx x' hx' heq
  have hx : x ∈ S := hx
  have hx' : x' ∈ S := hx'
  by_contra hne
  have hx1 := Finset.mem_filter.1 hx
  have hx2 := Finset.mem_filter.1 hx'
  have : ((S.erase x).erase x').card ≥ 1 := by
    have := Finset.card_erase_of_mem hx
    have h' : x' ∈ S.erase x := Finset.mem_erase.2 ⟨Ne.symm hne, hx'⟩
    have := Finset.card_erase_of_mem h'
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < ((S.erase x).erase x').card)
  simp only [Finset.mem_erase] at hz
  have hz3 := Finset.mem_filter.1 hz.2.2
  exact no_third_survivor hC e hI hx1.1 hx2.1 hz3.1 hx1.2 hx2.2 hz3.2 hne heq hz.2.1 hz.1

/-! ### Estimate `sign_bound` for a labelled code -/

lemma image_erase_of_injOn {α β : Type*} [DecidableEq α] [DecidableEq β] {S : Finset α}
    {w : α → β} (hinj : Set.InjOn w S) {x : α} (hx : x ∈ S) :
    (S.image w).erase (w x) = (S.erase x).image w := by
  ext b
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hb, a, ha, rfl⟩
    exact ⟨a, ⟨fun hax => hb (by rw [hax]), ha⟩, rfl⟩
  · rintro ⟨a, ⟨hax, ha⟩, rfl⟩
    exact ⟨fun h => hax (hinj ha hx h), a, ha, rfl⟩

/-- Estimate `sign_bound` transported along a labelling that is injective on `S`. -/
theorem weighted_parity_indexed {κ : Type*} [Fintype κ] [DecidableEq κ] {α : Type*}
    [DecidableEq α] (S : Finset α) (w : α → (κ → Fin 3)) (hinj : Set.InjOn w S)
    (htri : IsTrifferent (S.image w)) (a : α → ℝ) (c : α → α → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (hc : ∀ y z, |c y z| ≤ 1) :
    |∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
      a x * c y z * (1 / 2 : ℝ) ^ hammingDist (w y) (w z) *
        (-1 : ℝ) ^ rcount (w x) (w y) (w z)| ≤ 8 * lam ^ Fintype.card κ := by
  rcases S.eq_empty_or_nonempty with hS | ⟨s0, _⟩
  · rw [hS]; simp only [Finset.sum_empty, abs_zero]; exact mul_nonneg (by norm_num) (pow_nonneg lam_pos.le _)
  haveI : Nonempty α := ⟨s0⟩
  set g := Function.invFunOn w (S : Set α) with hg
  have hgw : ∀ x ∈ S, g (w x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have key := weighted_parity htri (fun x' => a (g x')) (fun y' z' => c (g y') (g z'))
    (fun _ => ha _) (fun _ _ => hc _ _)
  have e : ∑ x' ∈ S.image w, ∑ y' ∈ (S.image w).erase x', ∑ z' ∈ ((S.image w).erase x').erase y',
      a (g x') * c (g y') (g z') * (1 / 2 : ℝ) ^ hammingDist y' z' * (-1 : ℝ) ^ rcount x' y' z' =
      ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
        a x * c y z * (1 / 2 : ℝ) ^ hammingDist (w y) (w z) *
          (-1 : ℝ) ^ rcount (w x) (w y) (w z) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hinj1 : Set.InjOn w (S.erase x : Set α) :=
      hinj.mono (Finset.coe_subset.2 (Finset.erase_subset x S))
    rw [image_erase_of_injOn hinj hx, Finset.sum_image hinj1]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    have hinj2 : Set.InjOn w ((S.erase x).erase y : Set α) :=
      hinj1.mono (Finset.coe_subset.2 (Finset.erase_subset y _))
    rw [image_erase_of_injOn hinj1 hy, Finset.sum_image hinj2]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    have hyS : y ∈ S := Finset.mem_of_mem_erase hy
    have hzS : z ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
    rw [hgw x hx, hgw y hyS, hgw z hzS]
  rw [← e]
  exact key

/-! ### The local identity (5.3) -/

/-- Weights of the restriction: mark (`none`) with probability `p`, exclude the letter `e`
(`some e`) with probability `(1-p)/3`. -/
noncomputable def wtM (p : ℝ) : Option (Fin 3) → ℝ
  | none => p
  | some _ => (1 - p) / 3

/-- Local factor of the restricted sum: on a marked coordinate
`2^{-[b≠c]} (-1)^{R(a,b,c)}`; when the letter `e` is excluded, `b · 1{a, b, c ≠ e}`. -/
noncomputable def psiM : Option (Fin 3) → Fin 3 → Fin 3 → Fin 3 → ℝ
  | none, a, b, c =>
      (if b ≠ c then (1 / 2 : ℝ) else 1) * (if a ≠ b ∧ a ≠ c ∧ b ≠ c then -1 else 1)
  | some e, a, b, c => 3 / 2 * (if a ≠ e ∧ b ≠ e ∧ c ≠ e then 1 else 0)

/-- **(5.3)** `K(x,y,z) = (1-p) b β(x,y,z) + p 2^{-[y≠z]} (-1)^{R(x,y,z)}`, as an average. -/
lemma Kloc_eq_sumM (p : ℝ) (a b c : Fin 3) :
    Kloc (1 + 2 * p) a b c = ∑ o : Option (Fin 3), wtM p o * psiM o a b c := by
  rw [Fintype.sum_option]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Kloc, wtM, psiM, Fin.sum_univ_three] <;> ring

lemma prod_Kloc_eq_sumM (p : ℝ) (x y z : ι → Fin 3) :
    ∏ i, Kloc (1 + 2 * p) (x i) (y i) (z i) =
      ∑ ω : ι → Option (Fin 3), (∏ i, wtM p (ω i)) * ∏ i, psiM (ω i) (x i) (y i) (z i) := by
  simp_rw [Kloc_eq_sumM]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [← Finset.prod_mul_distrib]

/-- Marked coordinates of a restriction. -/
def markedM (ω : ι → Option (Fin 3)) : Finset ι := univ.filter (fun i => ω i = none)

lemma markedM_spec (ω : ι → Option (Fin 3)) : ∀ i, ω i = none → i ∈ markedM ω := by
  intro i hi; simp [markedM, hi]

/-- `b^{n - m}`: the factor `3/2` at each unmarked coordinate. -/
noncomputable def bfac (ω : ι → Option (Fin 3)) : ℝ :=
  ∏ i, (if ω i = none then (1 : ℝ) else 3 / 2)

lemma bfac_nonneg (ω : ι → Option (Fin 3)) : 0 ≤ bfac ω :=
  Finset.prod_nonneg (fun i _ => by split_ifs <;> norm_num)

/-- Local survival predicate. -/
def survM (o : Option (Fin 3)) (a b c : Fin 3) : Prop :=
  ∀ ℓ, o = some ℓ → a ≠ ℓ ∧ b ≠ ℓ ∧ c ≠ ℓ

instance (o : Option (Fin 3)) (a b c : Fin 3) : Decidable (survM o a b c) := by
  unfold survM; infer_instance

lemma psiM_eq (o : Option (Fin 3)) (a b c : Fin 3) :
    psiM o a b c = (if survM o a b c then (1 : ℝ) else 0) *
      (if o = none then (1 : ℝ) else 3 / 2) *
      ((if o = none ∧ b ≠ c then (1 / 2 : ℝ) else 1) *
        (if o = none ∧ (a ≠ b ∧ a ≠ c ∧ b ≠ c) then -1 else 1)) := by
  cases o with
  | none => simp [psiM, survM]
  | some e =>
    have : survM (some e) a b c ↔ (a ≠ e ∧ b ≠ e ∧ c ≠ e) := by
      unfold survM
      constructor
      · intro h; exact h e rfl
      · intro h ℓ hℓ; cases hℓ; exact h
    simp only [psiM, this, reduceCtorEq, false_and, if_false, mul_one]
    split_ifs <;> ring

lemma survives_iff_survM (ω : ι → Option (Fin 3)) (x y z : ι → Fin 3) :
    (Survives ω x ∧ Survives ω y ∧ Survives ω z) ↔ ∀ i, survM (ω i) (x i) (y i) (z i) := by
  unfold Survives survM
  constructor
  · rintro ⟨hx, hy, hz⟩ i ℓ hℓ
    exact ⟨hx i ℓ hℓ, hy i ℓ hℓ, hz i ℓ hℓ⟩
  · intro h
    exact ⟨fun i ℓ hℓ => (h i ℓ hℓ).1, fun i ℓ hℓ => (h i ℓ hℓ).2.1,
      fun i ℓ hℓ => (h i ℓ hℓ).2.2⟩

lemma prod_ite_and_const (ω : ι → Option (Fin 3)) (q : ι → Prop) [DecidablePred q] (c : ℝ) :
    ∏ i, (if ω i = none ∧ q i then c else 1) = c ^ ((markedM ω).filter q).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 2
  unfold markedM
  rw [Finset.filter_filter]

/-- **(5.4)** for a fixed restriction: the product of local factors is
`1{x,y,z survive} · b^{n-m} · 2^{-d(y_I,z_I)} (-1)^{r(x_I,y_I,z_I)}`. -/
lemma prod_psiM (ω : ι → Option (Fin 3)) (x y z : ι → Fin 3) :
    ∏ i, psiM (ω i) (x i) (y i) (z i) =
      (if Survives ω x ∧ Survives ω y ∧ Survives ω z then (1 : ℝ) else 0) * bfac ω *
      ((1 / 2 : ℝ) ^ hammingDist (restrictTo (markedM ω) y) (restrictTo (markedM ω) z) *
        (-1 : ℝ) ^ rcount (restrictTo (markedM ω) x) (restrictTo (markedM ω) y)
          (restrictTo (markedM ω) z)) := by
  simp_rw [psiM_eq]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    prod_ite_and_const ω (fun i => y i ≠ z i), prod_ite_and_const ω
      (fun i => x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i), hammingDist_restrictTo, rcount_restrictTo,
    Finset.prod_boole]
  congr 2
  · congr 1
    apply propext
    rw [survives_iff_survM]
    simp

/-! ### The restricted sums -/

/-- `E(x,y,z) = e^{t(d(x,y)-n/2)} e^{t(d(x,z)-n/2)}`. -/
noncomputable def Ew (t : ℝ) (x y z : ι → Fin 3) : ℝ :=
  Real.exp (t * (hammingDist x y - Fintype.card ι / 2)) *
    Real.exp (t * (hammingDist x z - Fintype.card ι / 2))

lemma Ew_expand (t : ℝ) (x y z : ι → Fin 3) :
    Ew t x y z = Real.exp (-(t * Fintype.card ι)) *
      (Real.exp (t * hammingDist x y) * Real.exp (t * hammingDist x z)) := by
  unfold Ew
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

/-- The restricted sum `Ψ(ω)` (the inner sum of (5.4), before averaging). -/
noncomputable def PsiM (C : Finset (ι → Fin 3)) (t : ℝ) (ω : ι → Option (Fin 3)) : ℝ :=
  ∑ x ∈ C, ∑ y ∈ C.erase x, ∑ z ∈ (C.erase x).erase y,
    Ew t x y z * ∏ i, psiM (ω i) (x i) (y i) (z i)

lemma sum3_swap {α β : Type*} (S : Finset α) (Y : α → Finset α) (Z : α → α → Finset α)
    (B : Finset β) (f : α → α → α → β → ℝ) :
    ∑ x ∈ S, ∑ y ∈ Y x, ∑ z ∈ Z x y, ∑ b ∈ B, f x y z b =
      ∑ b ∈ B, ∑ x ∈ S, ∑ y ∈ Y x, ∑ z ∈ Z x y, f x y z b := by
  have h1 : ∀ x y, ∑ z ∈ Z x y, ∑ b ∈ B, f x y z b = ∑ b ∈ B, ∑ z ∈ Z x y, f x y z b :=
    fun x y => Finset.sum_comm
  have h2 : ∀ x, ∑ y ∈ Y x, ∑ b ∈ B, ∑ z ∈ Z x y, f x y z b =
      ∑ b ∈ B, ∑ y ∈ Y x, ∑ z ∈ Z x y, f x y z b := fun x => Finset.sum_comm
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => h1 x y)),
    Finset.sum_congr rfl (fun x _ => h2 x)]
  exact Finset.sum_comm

/-- The restricted representation of `W - D`. -/
lemma W_sub_D_restrictedM (C : Finset (ι → Fin 3)) (t p : ℝ) :
    Wpoly C t (1 + 2 * p) - Dpoly C t (1 + 2 * p) =
      (1 / (C.card : ℝ)) * ∑ ω : ι → Option (Fin 3), (∏ i, wtM p (ω i)) * PsiM C t ω := by
  rw [W_sub_D]
  congr 1
  simp_rw [prod_Kloc_eq_sumM, Finset.mul_sum]
  rw [sum3_swap]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  unfold PsiM
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ =>
    Finset.sum_congr rfl (fun z _ => ?_)))
  unfold Ew; ring

lemma sum3_filter {α : Type*} [DecidableEq α] (C : Finset α) (P : α → Prop) [DecidablePred P]
    (F : α → α → α → ℝ) :
    ∑ x ∈ C, ∑ y ∈ C.erase x, ∑ z ∈ (C.erase x).erase y,
      (if P x ∧ P y ∧ P z then (1 : ℝ) else 0) * F x y z =
    ∑ x ∈ C.filter P, ∑ y ∈ (C.filter P).erase x, ∑ z ∈ ((C.filter P).erase x).erase y,
      F x y z := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : P x
  · rw [if_pos hx, ← Finset.filter_erase, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hy : P y
    · rw [if_pos hy, ← Finset.filter_erase, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases hz : P z <;> simp [hx, hy, hz]
    · rw [if_neg hy]; exact Finset.sum_eq_zero (fun z _ => by simp [hy])
  · rw [if_neg hx]
    exact Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero (fun z _ => by simp [hx]))

set_option maxHeartbeats 4000000 in
/-- **The restricted bound.** For every restriction `ω`,
`|Ψ(ω)| ≤ 8 e^{6tn} b^{n-m} Λ^m`, where `m` is the number of marked coordinates. -/
theorem PsiM_bound {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) {t : ℝ} (ht : 0 ≤ t)
    (ω : ι → Option (Fin 3)) :
    |PsiM C t ω| ≤ 8 * Real.exp (5 * t * Fintype.card ι) *
      (bfac ω * lam ^ (markedM ω).card) := by
  set I := markedM ω with hI
  set S := C.filter (Survives ω) with hS
  set n := Fintype.card ι with hn
  set Λ := lam with hΛ
  have hΛ0 : 0 ≤ Λ := lam_pos.le
  -- restrict to survivors
  have hrw : PsiM C t ω = bfac ω * ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
      Ew t x y z * ((1 / 2 : ℝ) ^ hammingDist (restrictTo I y) (restrictTo I z) *
        (-1 : ℝ) ^ rcount (restrictTo I x) (restrictTo I y) (restrictTo I z)) := by
    unfold PsiM
    simp_rw [prod_psiM]
    have e : ∀ x y z : ι → Fin 3, Ew t x y z *
        ((if Survives ω x ∧ Survives ω y ∧ Survives ω z then (1 : ℝ) else 0) * bfac ω *
          ((1 / 2 : ℝ) ^ hammingDist (restrictTo (markedM ω) y) (restrictTo (markedM ω) z) *
            (-1 : ℝ) ^ rcount (restrictTo (markedM ω) x) (restrictTo (markedM ω) y)
              (restrictTo (markedM ω) z))) =
        (if Survives ω x ∧ Survives ω y ∧ Survives ω z then (1 : ℝ) else 0) *
          (bfac ω * (Ew t x y z * ((1 / 2 : ℝ) ^ hammingDist (restrictTo I y) (restrictTo I z) *
            (-1 : ℝ) ^ rcount (restrictTo I x) (restrictTo I y) (restrictTo I z)))) := by
      intro x y z; rw [hI]; ring
    simp_rw [e]
    rw [sum3_filter C (Survives ω)]
    simp_rw [Finset.mul_sum]
    rfl
  rw [hrw, abs_mul, abs_of_nonneg (bfac_nonneg ω)]
  rw [show 8 * Real.exp (5 * t * n) * (bfac ω * Λ ^ I.card) =
    bfac ω * (8 * Real.exp (5 * t * n) * Λ ^ I.card) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (bfac_nonneg ω)
  have hb0 : 0 ≤ 8 * Real.exp (5 * t * n) * Λ ^ I.card := by positivity
  -- at most two survivors: the sum is empty
  by_cases h3 : S.card ≤ 2
  · have hz : ∀ x ∈ S, ∀ y ∈ S.erase x, (S.erase x).erase y = ∅ := by
      intro x hx y hy
      have h1 := Finset.card_erase_of_mem hx
      have h2 := Finset.card_erase_of_mem hy
      apply Finset.card_eq_zero.1
      have := Finset.card_erase_le (s := S.erase x) (a := y)
      omega
    rw [Finset.sum_eq_zero (fun x hx => Finset.sum_eq_zero (fun y hy => by
      rw [hz x hx y hy, Finset.sum_empty])), abs_zero]
    exact hb0
  push_neg at h3
  have hinj := survivors_injOn hC ω (markedM_spec ω) h3
  have htri : IsTrifferent (S.image (restrictTo I)) :=
    isTrifferent_image_survivors hC ω (markedM_spec ω)
  have hcardI : Fintype.card I = I.card := Fintype.card_coe I
  -- expand the exponential weights
  have hexp : ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
      Ew t x y z * ((1 / 2 : ℝ) ^ hammingDist (restrictTo I y) (restrictTo I z) *
        (-1 : ℝ) ^ rcount (restrictTo I x) (restrictTo I y) (restrictTo I z)) =
      ∑ σ : ι → Option (Fin 3), ∑ τ : ι → Option (Fin 3),
        Real.exp (-(t * n)) * ((∏ i, optCoef t (σ i)) * (∏ i, optCoef t (τ i))) *
        ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
          ((∏ i, optF (σ i) (x i)) * (∏ i, optF (τ i) (x i))) *
            ((∏ i, optG (σ i) (y i)) * (∏ i, optG (τ i) (z i))) *
            (1 / 2 : ℝ) ^ hammingDist (restrictTo I y) (restrictTo I z) *
            (-1 : ℝ) ^ rcount (restrictTo I x) (restrictTo I y) (restrictTo I z) := by
    have e1 : ∀ x y z : ι → Fin 3,
        Ew t x y z * ((1 / 2 : ℝ) ^ hammingDist (restrictTo I y) (restrictTo I z) *
          (-1 : ℝ) ^ rcount (restrictTo I x) (restrictTo I y) (restrictTo I z)) =
        ∑ σ : ι → Option (Fin 3), ∑ τ : ι → Option (Fin 3),
          Real.exp (-(t * n)) * ((∏ i, optCoef t (σ i)) * (∏ i, optCoef t (τ i))) *
          (((∏ i, optF (σ i) (x i)) * (∏ i, optF (τ i) (x i))) *
            ((∏ i, optG (σ i) (y i)) * (∏ i, optG (τ i) (z i))) *
            (1 / 2 : ℝ) ^ hammingDist (restrictTo I y) (restrictTo I z) *
            (-1 : ℝ) ^ rcount (restrictTo I x) (restrictTo I y) (restrictTo I z)) := by
      intro x y z
      rw [Ew_expand, exp_dist_expand, exp_dist_expand, Finset.sum_mul_sum, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      ring
    simp_rw [e1]
    rw [sum3_swap]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [sum3_swap]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    simp_rw [Finset.mul_sum]
  rw [hexp]
  -- each term is bounded by `sign_bound` on the projected code
  have hT : ∀ σ τ : ι → Option (Fin 3),
      |∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
          ((∏ i, optF (σ i) (x i)) * (∏ i, optF (τ i) (x i))) *
            ((∏ i, optG (σ i) (y i)) * (∏ i, optG (τ i) (z i))) *
            (1 / 2 : ℝ) ^ hammingDist (restrictTo I y) (restrictTo I z) *
            (-1 : ℝ) ^ rcount (restrictTo I x) (restrictTo I y) (restrictTo I z)| ≤
        8 * Λ ^ I.card := by
    intro σ τ
    have ha : ∀ x : ι → Fin 3, |(∏ i, optF (σ i) (x i)) * (∏ i, optF (τ i) (x i))| ≤ 1 := by
      intro x
      have h1 := prod_mem_unit (fun i => optF_mem (σ i) (x i))
      have h2 := prod_mem_unit (fun i => optF_mem (τ i) (x i))
      rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
      exact mul_le_one₀ h1.2 h2.1 h2.2
    have hc : ∀ y z : ι → Fin 3, |(∏ i, optG (σ i) (y i)) * (∏ i, optG (τ i) (z i))| ≤ 1 := by
      intro y z
      have h1 := prod_mem_unit (fun i => optG_mem (σ i) (y i))
      have h2 := prod_mem_unit (fun i => optG_mem (τ i) (z i))
      rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
      exact mul_le_one₀ h1.2 h2.1 h2.2
    have := weighted_parity_indexed S (restrictTo I) hinj htri
      (fun x => (∏ i, optF (σ i) (x i)) * (∏ i, optF (τ i) (x i)))
      (fun y z => (∏ i, optG (σ i) (y i)) * (∏ i, optG (τ i) (z i))) ha hc
    rw [hcardI] at this
    exact this
  have hcoef : ∀ σ : ι → Option (Fin 3), 0 ≤ ∏ i, optCoef t (σ i) :=
    fun σ => Finset.prod_nonneg (fun i _ => optCoef_nonneg ht _)
  have hsc := sum_optCoef_le (ι := ι) ht
  have hE1 : Real.exp (-(t * n)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have : (0 : ℝ) ≤ t * n := by positivity
    linarith
  calc |∑ σ : ι → Option (Fin 3), ∑ τ : ι → Option (Fin 3),
        Real.exp (-(t * n)) * ((∏ i, optCoef t (σ i)) * (∏ i, optCoef t (τ i))) *
        ∑ x ∈ S, ∑ y ∈ S.erase x, ∑ z ∈ (S.erase x).erase y,
          ((∏ i, optF (σ i) (x i)) * (∏ i, optF (τ i) (x i))) *
            ((∏ i, optG (σ i) (y i)) * (∏ i, optG (τ i) (z i))) *
            (1 / 2 : ℝ) ^ hammingDist (restrictTo I y) (restrictTo I z) *
            (-1 : ℝ) ^ rcount (restrictTo I x) (restrictTo I y) (restrictTo I z)|
      ≤ ∑ σ : ι → Option (Fin 3), ∑ τ : ι → Option (Fin 3),
          Real.exp (-(t * n)) * ((∏ i, optCoef t (σ i)) * (∏ i, optCoef t (τ i))) *
            (8 * Λ ^ I.card) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun σ _ => ?_))
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun τ _ => ?_))
        rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (hcoef σ) (hcoef τ)))]
        exact mul_le_mul_of_nonneg_left (hT σ τ)
          (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hcoef σ) (hcoef τ)))
    _ = Real.exp (-(t * n)) * ((∑ σ : ι → Option (Fin 3), ∏ i, optCoef t (σ i)) *
          (∑ τ : ι → Option (Fin 3), ∏ i, optCoef t (τ i))) * (8 * Λ ^ I.card) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ Real.exp (-(t * n)) * (Real.exp (3 * t * n) * Real.exp (3 * t * n)) *
          (8 * Λ ^ I.card) := by
        have h0 : 0 ≤ ∑ σ : ι → Option (Fin 3), ∏ i, optCoef t (σ i) :=
          Finset.sum_nonneg (fun σ _ => hcoef σ)
        gcongr
    _ = 8 * Real.exp (5 * t * n) * Λ ^ I.card := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf

/-! ### Averaging over the restriction -/

lemma bfac_mul_pow (ω : ι → Option (Fin 3)) (Λ : ℝ) :
    bfac ω * Λ ^ (markedM ω).card =
      ∏ i, (if ω i = none then Λ else 3 / 2) := by
  have h1 : Λ ^ (markedM ω).card = ∏ i, (if ω i = none then Λ else 1) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]; rfl
  rw [h1, bfac, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  split_ifs <;> ring

lemma avg_restriction (p Λ : ℝ) :
    ∑ ω : ι → Option (Fin 3), (∏ i, wtM p (ω i)) * (bfac ω * Λ ^ (markedM ω).card) =
      (p * Λ + 3 / 2 * (1 - p)) ^ Fintype.card ι := by
  simp_rw [bfac_mul_pow, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : ι) (o : Option (Fin 3)) =>
    wtM p o * (if o = none then Λ else 3 / 2))]
  rw [Finset.prod_const, Finset.card_univ]
  congr 1
  rw [Fintype.sum_option]
  simp [wtM, Fin.sum_univ_three]
  ring

end Trifferent
