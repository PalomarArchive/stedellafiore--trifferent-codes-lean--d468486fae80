module

public import TrifferentCodes.Imports
public import TrifferentCodes.Definitions

@[expose] public section

/-!
# Trifferent codes: definitions and the box (mask) argument

This file formalizes Section 2 (first part) of the paper:

* the definition of trifferent codes;
* the box characterization (2.1): a trifferent code meets every box `B(q)` in at most
  two words;
* a weighted version of the box averaging argument (`mask_sum_le`), from which we derive
  `|C| ≤ 2 (3/2)^n`, the anchored inequality (2.2), the sphere bound `|Y| ≤ 2^{k+1}`
  and the combinatorial form of the upper bound in `centred_distance`;
* the projection (restriction) lemma: if one symbol is excluded at every coordinate
  outside `I`, the survivors project injectively onto a trifferent code on `I`.

Words of length `n` are modelled as functions `ι → Fin 3` for a finite index type `ι`
(later `ι = Fin n`, or a subtype of coordinates).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Finset

namespace Trifferent

section Basic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma IsTrifferent.mono {C D : Finset (ι → Fin 3)} (h : IsTrifferent C) (hDC : D ⊆ C) :
    IsTrifferent D := fun x hx y hy z hz => h x (hDC hx) y (hDC hy) z (hDC hz)

/-- Three letters avoiding a common letter cannot be pairwise distinct. -/
lemma fin3_pigeon {a b c q : Fin 3} (ha : a ≠ q) (hb : b ≠ q) (hc : c ≠ q)
    (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  revert a b c q; decide

/-- **(2.1)** A trifferent code meets every box `B(q) = {x : x i ≠ q i ∀ i}` in at most
two words. -/
theorem card_filter_avoid_le_two {C : Finset (ι → Fin 3)} (hC : IsTrifferent C)
    (q : ι → Fin 3) : (C.filter (fun x => ∀ i, x i ≠ q i)).card ≤ 2 := by
  by_contra h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 (not_le.1 h)
  simp only [Finset.mem_filter] at hx hy hz
  obtain ⟨i, h1, h2, h3⟩ := hC x hx.1 y hy.1 z hz.1 hxy hxz hyz
  exact h3 (fin3_pigeon (hx.2 i) (hy.2 i) (hz.2 i) h1 h2)

/-- Expansion of a product of restricted sums as a sum over masks. -/
lemma prod_sum_ne_eq (w : ι → Fin 3 → ℝ) (y : ι → Fin 3) :
    ∏ i, (∑ a ∈ univ.filter (fun a => a ≠ y i), w i a) =
      ∑ q : ι → Fin 3, (∏ i, w i (q i)) * (if ∀ i, y i ≠ q i then (1:ℝ) else 0) := by
  have h1 : ∀ i, (∑ a ∈ univ.filter (fun a => a ≠ y i), w i a) =
      ∑ a, (if a ≠ y i then w i a else 0) := fun i => Finset.sum_filter _ _
  simp_rw [h1]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  by_cases h : ∀ i, y i ≠ q i
  · rw [if_pos h, mul_one]
    exact Finset.prod_congr rfl (fun i _ => if_pos (Ne.symm (h i)))
  · rw [if_neg h, mul_zero]
    push_neg at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (by simp [hi]))

/-- **Weighted mask argument.** Choose the mask `q` with (unnormalized) weight
`∏ i, w i (q i)`; at most two codewords avoid any mask by (2.1). -/
theorem mask_sum_le {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) (w : ι → Fin 3 → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) :
    ∑ y ∈ C, ∏ i, (∑ a ∈ univ.filter (fun a => a ≠ y i), w i a) ≤
      2 * ∏ i, ∑ a, w i a := by
  calc ∑ y ∈ C, ∏ i, (∑ a ∈ univ.filter (fun a => a ≠ y i), w i a)
      = ∑ q : ι → Fin 3, (∏ i, w i (q i)) *
          ((C.filter (fun y => ∀ i, y i ≠ q i)).card : ℝ) := by
        simp_rw [prod_sum_ne_eq]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [← Finset.mul_sum, Finset.card_filter]
        push_cast
        rfl
    _ ≤ ∑ q : ι → Fin 3, (∏ i, w i (q i)) * 2 := by
        gcongr with q
        · exact Finset.prod_nonneg (fun i _ => hw i (q i))
        · exact_mod_cast card_filter_avoid_le_two hC q
    _ = 2 * ∏ i, ∑ a, w i a := by
        rw [← Finset.sum_mul, Fintype.prod_sum, mul_comm]

lemma card_filter_eq_sub_hammingDist (v y : ι → Fin 3) :
    (univ.filter (fun i => y i = v i)).card = Fintype.card ι - hammingDist v y := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset ι))
    (fun i => y i = v i)
  have h2 : (univ.filter (fun i => ¬ y i = v i)).card = hammingDist v y := by
    unfold hammingDist
    congr 1
    ext i
    simp [eq_comm]
  rw [h2, Finset.card_univ] at h
  omega

/-- A distance-weighted consequence of the mask argument: for `α, β ≥ 0`,
`∑_{y ∈ C} (2β)^{n - d(v,y)} (α+β)^{d(v,y)} ≤ 2 (α + 2β)^n`.
It is obtained with mask weights `α` on the letter `v i` and `β` on the other two. -/
theorem sum_weight_dist_le {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) (v : ι → Fin 3)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∑ y ∈ C, (2 * β) ^ (Fintype.card ι - hammingDist v y) * (α + β) ^ hammingDist v y
      ≤ 2 * (α + 2 * β) ^ Fintype.card ι := by
  have h := mask_sum_le hC (fun i a => if a = v i then α else β)
    (fun i a => by split_ifs <;> assumption)
  have hloc : ∀ b c : Fin 3, (∑ a ∈ univ.filter (fun a => a ≠ b),
      (if a = c then α else β)) = if b = c then 2 * β else α + β := by
    intro b c
    fin_cases b <;> fin_cases c <;> simp [Finset.sum_filter, Fin.sum_univ_three] <;> ring
  have htot : ∀ c : Fin 3, (∑ a : Fin 3, (if a = c then α else β)) = α + 2 * β := by
    intro c; fin_cases c <;> simp [Fin.sum_univ_three] <;> ring
  simp only [hloc, htot, Finset.prod_const, Finset.card_univ] at h
  refine le_of_eq_of_le ?_ h
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  congr 2
  · exact (card_filter_eq_sub_hammingDist v y).symm
  · unfold hammingDist
    congr 1
    ext i
    simp [eq_comm]

/-- `|C| ≤ 2 (3/2)^n`, in the form `|C| 2^n ≤ 2 * 3^n`. -/
theorem card_mul_two_pow_le {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) :
    (C.card : ℝ) * 2 ^ Fintype.card ι ≤ 2 * 3 ^ Fintype.card ι := by
  have h := sum_weight_dist_le hC (fun _ => 0) (α := 1) (β := 1) zero_le_one zero_le_one
  have e : ∀ y ∈ C, (2 * (1:ℝ)) ^ (Fintype.card ι - hammingDist (fun _ => (0 : Fin 3)) y) *
      (1 + 1) ^ hammingDist (fun _ => (0 : Fin 3)) y = 2 ^ Fintype.card ι := by
    intro y _
    rw [show (2 * (1:ℝ)) = 2 by norm_num, show (1 + 1 : ℝ) = 2 by norm_num, ← pow_add,
      Nat.sub_add_cancel (hammingDist_le_card_fintype)]
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul] at h
  norm_num at h
  linarith

/-- `|C| ≤ 2 (3/2)^n`. -/
theorem card_le {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) :
    (C.card : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ Fintype.card ι := by
  have h := card_mul_two_pow_le hC
  have h2 : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ h2]
  linarith

/-- `∑_{y ∈ C} 2^{-d(v,y)} ≤ 2` for every word `v`. -/
theorem sum_half_pow_dist_le {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) (v : ι → Fin 3) :
    ∑ y ∈ C, (1 / 2 : ℝ) ^ hammingDist v y ≤ 2 := by
  have h := sum_weight_dist_le hC v (α := 0) (β := 1) le_rfl zero_le_one
  have e : ∀ y ∈ C, (2 * (1:ℝ)) ^ (Fintype.card ι - hammingDist v y) *
      (0 + 1) ^ hammingDist v y = 2 ^ Fintype.card ι * (1 / 2 : ℝ) ^ hammingDist v y := by
    intro y _
    have hd : hammingDist v y ≤ Fintype.card ι := hammingDist_le_card_fintype
    rw [show (2 * (1:ℝ)) = 2 by norm_num, zero_add, one_pow, mul_one]
    rw [show (2:ℝ) ^ Fintype.card ι = 2 ^ (Fintype.card ι - hammingDist v y) *
      2 ^ hammingDist v y by rw [← pow_add, Nat.sub_add_cancel hd]]
    rw [mul_assoc, ← mul_pow]
    norm_num
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum] at h
  have h2 : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  have h3 : (0 + 2 * 1 : ℝ) = 2 := by norm_num
  rw [h3] at h
  nlinarith

/-- **(2.2)** The anchored inequality: for `x ∈ C`, `∑_{y ∈ C, y ≠ x} 2^{-d(x,y)} ≤ 1`. -/
theorem anchored {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) {x : ι → Fin 3} (hx : x ∈ C) :
    ∑ y ∈ C.erase x, (1 / 2 : ℝ) ^ hammingDist x y ≤ 1 := by
  have h := sum_half_pow_dist_le hC x
  rw [← Finset.add_sum_erase C _ hx, hammingDist_self, pow_zero] at h
  linarith

/-- Sphere bound: if all members of `Y` are at distance `k` from `c`, then
`|Y| ≤ 2^{k+1}`, in the form `|Y| 2^{-k} ≤ 2`. -/
theorem card_sphere_le {Y : Finset (ι → Fin 3)} (hY : IsTrifferent Y) (c : ι → Fin 3) (k : ℕ)
    (hk : ∀ y ∈ Y, hammingDist c y = k) :
    (Y.card : ℝ) * (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h := sum_half_pow_dist_le hY c
  rw [Finset.sum_congr rfl (fun y hy => by rw [hk y hy]), Finset.sum_const, nsmul_eq_mul] at h
  exact h

/-- **Upper bound in `centred_distance`, combinatorial form.** For `z ≥ 1/2`,
`∑_{y ∈ C} z^{d(v,y)} ≤ 2 ((1+2z)/2)^n`, in the form
`2^n ∑_y z^{d(v,y)} ≤ 2 (1+2z)^n`. -/
theorem sum_pow_dist_le {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) (v : ι → Fin 3)
    {z : ℝ} (hz : 1 / 2 ≤ z) :
    2 ^ Fintype.card ι * ∑ y ∈ C, z ^ hammingDist v y ≤ 2 * (1 + 2 * z) ^ Fintype.card ι := by
  have h := sum_weight_dist_le hC v (α := 2 * z - 1) (β := 1) (by linarith) zero_le_one
  have e : ∀ y ∈ C, (2 * (1:ℝ)) ^ (Fintype.card ι - hammingDist v y) *
      (2 * z - 1 + 1) ^ hammingDist v y = 2 ^ Fintype.card ι * z ^ hammingDist v y := by
    intro y _
    have hd : hammingDist v y ≤ Fintype.card ι := hammingDist_le_card_fintype
    rw [show (2 * (1:ℝ)) = 2 by norm_num, show 2 * z - 1 + 1 = 2 * z by ring, mul_pow]
    rw [show (2:ℝ) ^ Fintype.card ι = 2 ^ (Fintype.card ι - hammingDist v y) *
      2 ^ hammingDist v y by rw [← pow_add, Nat.sub_add_cancel hd]]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum] at h
  have h3 : 2 * z - 1 + 2 * 1 = 1 + 2 * z := by ring
  rw [h3] at h
  exact h

/-! ### Exclusion patterns and projections -/

/-- If at every coordinate `i` with `e i = some ℓ` the letter `ℓ` is excluded, then any three
surviving codewords have a rainbow coordinate at which nothing is excluded. -/
lemma rainbow_free {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) (e : ι → Option (Fin 3))
    {x y z : ι → Fin 3} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (sx : ∀ i ℓ, e i = some ℓ → x i ≠ ℓ) (sy : ∀ i ℓ, e i = some ℓ → y i ≠ ℓ)
    (sz : ∀ i ℓ, e i = some ℓ → z i ≠ ℓ) :
    ∃ i, e i = none ∧ x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i := by
  obtain ⟨i, h1, h2, h3⟩ := hC x hx y hy z hz hxy hxz hyz
  refine ⟨i, ?_, h1, h2, h3⟩
  cases he : e i with
  | none => rfl
  | some ℓ => exact absurd (fin3_pigeon (sx i ℓ he) (sy i ℓ he) (sz i ℓ he) h1 h2) h3

/-- Restriction of a word to a set of coordinates. -/
def restrictTo (I : Finset ι) (x : ι → Fin 3) : I → Fin 3 := fun i => x i.1

/-- Survivors of an exclusion pattern. -/
def Survives (e : ι → Option (Fin 3)) (x : ι → Fin 3) : Prop :=
  ∀ i ℓ, e i = some ℓ → x i ≠ ℓ

instance (e : ι → Option (Fin 3)) : DecidablePred (Survives e) := fun x => by
  unfold Survives; infer_instance

/-- Two distinct survivors that agree on the free coordinates admit no third survivor. -/
lemma no_third_survivor {C : Finset (ι → Fin 3)} (hC : IsTrifferent C)
    (e : ι → Option (Fin 3)) {I : Finset ι} (hI : ∀ i, e i = none → i ∈ I)
    {x x' z : ι → Fin 3} (hx : x ∈ C) (hx' : x' ∈ C) (hz : z ∈ C)
    (sx : Survives e x) (sx' : Survives e x') (sz : Survives e z)
    (hne : x ≠ x') (heq : restrictTo I x = restrictTo I x') (hzx : z ≠ x) (hzx' : z ≠ x') :
    False := by
  obtain ⟨i, hi, h1, -, -⟩ := rainbow_free hC e hx hx' hz hne (Ne.symm hzx) (Ne.symm hzx')
    sx sx' sz
  exact h1 (congrFun heq ⟨i, hI i hi⟩)

/-- **Projection lemma.** The survivors of an exclusion pattern project to a trifferent code
on the free coordinates. -/
lemma isTrifferent_image_survivors {C : Finset (ι → Fin 3)} (hC : IsTrifferent C)
    (e : ι → Option (Fin 3)) {I : Finset ι} (hI : ∀ i, e i = none → i ∈ I) :
    IsTrifferent ((C.filter (Survives e)).image (restrictTo I)) := by
  intro x' hx' y' hy' z' hz' hxy hxz hyz
  simp only [Finset.mem_image, Finset.mem_filter] at hx' hy' hz'
  obtain ⟨x, ⟨hx, sx⟩, rfl⟩ := hx'
  obtain ⟨y, ⟨hy, sy⟩, rfl⟩ := hy'
  obtain ⟨z, ⟨hz, sz⟩, rfl⟩ := hz'
  have hxy' : x ≠ y := fun h => hxy (by rw [h])
  have hxz' : x ≠ z := fun h => hxz (by rw [h])
  have hyz' : y ≠ z := fun h => hyz (by rw [h])
  obtain ⟨i, hi, h1, h2, h3⟩ := rainbow_free hC e hx hy hz hxy' hxz' hyz' sx sy sz
  exact ⟨⟨i, hI i hi⟩, h1, h2, h3⟩

/-- The survivors of an exclusion pattern number at most `2 (3/2)^{|I|}`. -/
lemma card_survivors_le {C : Finset (ι → Fin 3)} (hC : IsTrifferent C)
    (e : ι → Option (Fin 3)) {I : Finset ι} (hI : ∀ i, e i = none → i ∈ I) :
    ((C.filter (Survives e)).card : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ I.card := by
  set S := C.filter (Survives e) with hS
  by_cases h3 : S.card ≤ 2
  · have : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ I.card := one_le_pow₀ (by norm_num)
    have : (S.card : ℝ) ≤ 2 := by exact_mod_cast h3
    linarith
  · push_neg at h3
    have hinj : Set.InjOn (restrictTo I) S := by
      intro x hx x' hx' heq
      by_contra hne
      have hx1 := Finset.mem_filter.1 hx
      have hx2 := Finset.mem_filter.1 hx'
      -- find a third survivor
      have : ((S.erase x).erase x').card ≥ 1 := by
        have := Finset.card_erase_of_mem hx
        have h' : x' ∈ S.erase x := Finset.mem_erase.2 ⟨Ne.symm hne, hx'⟩
        have := Finset.card_erase_of_mem h'
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < ((S.erase x).erase x').card)
      simp only [Finset.mem_erase] at hz
      have hz3 := Finset.mem_filter.1 hz.2.2
      exact no_third_survivor hC e hI hx1.1 hx2.1 hz3.1 hx1.2 hx2.2 hz3.2 hne heq hz.2.1 hz.1
    have hcard : (S.image (restrictTo I)).card = S.card := Finset.card_image_of_injOn hinj
    have hT := card_le (isTrifferent_image_survivors hC e hI)
    rw [hcard, Fintype.card_coe] at hT
    exact hT

end Basic

end Trifferent
