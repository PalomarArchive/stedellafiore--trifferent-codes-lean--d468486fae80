module

public import TrifferentCodes.WeightedPairs

@[expose] public section

/-!
# The polynomials `P` and `D` of Section 2.3

`P(s) = (1/M) ∑_x ∑_S s^{|S|} (∑_{y ≠ x} w_{xy} 2^{-d(x,y)} ∏_{i∈S} η(x_i,y_i))²`, `P_def`, with
`w_{xy} = e^{t(d(x,y)-n/2)}` and `η(a,a) = 0`, `η(a,a+1) = 1`, `η(a,a+2) = -1`. We write the
coefficients explicitly (`indCoef x y S = 2^{-d(x,y)} ∏_{i∈S} η(x_i,y_i)`):

* `gcoef C t x S = ∑_{y ≠ x} w_{xy} · indCoef x y S`,
* `wcoef C t j = (1/M) ∑_x ∑_{|S| = j} gcoef C t x S ^ 2`  (nonnegative coefficients of `P`),
* `dcoef C t j = (1/M) ∑_{x ≠ y} w_{xy}² 4^{-d} binom(d, j)`  (coefficients of `D`),

and `Wpoly C t s = P(s)`, `Dpoly C t s = D(s)`. Facts:

* `W_eq_triple`, `local_K`: summing over `S` gives one local factor per coordinate, `P_product`;
* `D_eq`: `D(s) = (1/M) ∑_{x≠y} e^{2t(d-n/2)} ((1+s)/4)^d`, `D_def`;
* `W_sub_D`: `f = P - D` is the sum over distinct triples;
* `W_one_eq_D_one`: `P(1) = D(1)`, `P_D_one`;
* `wcoef_zero_ge`: `P(0) ≥ ((1/|C|) ∑_{x≠y} 2^{-d} e^{t(d-n/2)})²` (Jensen), first step of `P_zero`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Finset

namespace Trifferent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A sign on ordered pairs of letters with `sg a b * sg a c = -1` for distinct `a, b, c`. -/
def sg (a b : Fin 3) : ℝ := if b = a + 1 then 1 else -1

/-- Fourier coefficient at `S` of the indicator of `{q ∈ B(x) : y ∈ B(q)}` on the cube
`B(x)` (uniform measure). -/
noncomputable def indCoef (x y : ι → Fin 3) (S : Finset ι) : ℝ :=
  if ∀ i ∈ S, x i ≠ y i then (1 / 2 : ℝ) ^ hammingDist x y * ∏ i ∈ S, sg (x i) (y i) else 0

/-- Fourier coefficients of `g_{x,t}`. -/
noncomputable def gcoef (C : Finset (ι → Fin 3)) (t : ℝ) (x : ι → Fin 3) (S : Finset ι) : ℝ :=
  ∑ y ∈ C.erase x, Real.exp (t * (hammingDist x y - Fintype.card ι / 2)) * indCoef x y S

/-- Coefficients of `W_t`. -/
noncomputable def wcoef (C : Finset (ι → Fin 3)) (t : ℝ) (j : ℕ) : ℝ :=
  (1 / (C.card : ℝ)) * ∑ x ∈ C, ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => S.card = j),
    gcoef C t x S ^ 2

/-- Coefficients of `D_t`. -/
noncomputable def dcoef (C : Finset (ι → Fin 3)) (t : ℝ) (j : ℕ) : ℝ :=
  (1 / (C.card : ℝ)) * ∑ x ∈ C, ∑ y ∈ C.erase x,
    Real.exp (2 * t * (hammingDist x y - Fintype.card ι / 2)) *
      (1 / 4 : ℝ) ^ hammingDist x y * ((hammingDist x y).choose j : ℝ)

/-- `W_t(s)`, equation (4.2). -/
noncomputable def Wpoly (C : Finset (ι → Fin 3)) (t s : ℝ) : ℝ :=
  ∑ j ∈ range (Fintype.card ι + 1), wcoef C t j * s ^ j

/-- `D_t(s)`, equation (4.3). -/
noncomputable def Dpoly (C : Finset (ι → Fin 3)) (t s : ℝ) : ℝ :=
  ∑ j ∈ range (Fintype.card ι + 1), dcoef C t j * s ^ j

/-- The local factors `K_s(x,y,z)` (the table after `local_factor`). -/
noncomputable def Kloc (s : ℝ) (a b c : Fin 3) : ℝ :=
  if a = b ∧ b = c then 1 else if b = c then (1 + s) / 4 else if a = b ∨ a = c then 1 / 2
  else (1 - s) / 4

lemma wcoef_nonneg (C : Finset (ι → Fin 3)) (t : ℝ) (j : ℕ) : 0 ≤ wcoef C t j := by
  unfold wcoef
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

lemma dcoef_nonneg (C : Finset (ι → Fin 3)) (t : ℝ) (j : ℕ) : 0 ≤ dcoef C t j := by
  unfold dcoef
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => by positivity)))

/-- `2^{-d(x,y)}` as a product of local factors. -/
lemma half_pow_dist_eq_prod (x y : ι → Fin 3) :
    (1 / 2 : ℝ) ^ hammingDist x y = ∏ i, (if x i ≠ y i then (1 / 2 : ℝ) else 1) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

/-- The local identity behind `W_eq_triple`. -/
lemma local_K (s : ℝ) (a b c : Fin 3) :
    (if a ≠ b then (1 / 2 : ℝ) else 1) * (if a ≠ c then (1 / 2 : ℝ) else 1) *
      (1 + (if a ≠ b ∧ a ≠ c then sg a b * sg a c * s else 0)) = Kloc s a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Kloc, sg] <;> ring

/-- `∑_S indCoef x y S · indCoef x z S · s^{|S|} = ∏_i K_s(x_i,y_i,z_i)`. -/
lemma sum_indCoef_mul (s : ℝ) (x y z : ι → Fin 3) :
    ∑ S : Finset ι, indCoef x y S * indCoef x z S * s ^ S.card =
      ∏ i, Kloc s (x i) (y i) (z i) := by
  set α : ι → ℝ := fun i =>
    (if x i ≠ y i then (1 / 2 : ℝ) else 1) * (if x i ≠ z i then (1 / 2 : ℝ) else 1)
  set β : ι → ℝ := fun i =>
    if x i ≠ y i ∧ x i ≠ z i then sg (x i) (y i) * sg (x i) (z i) * s else 0
  have hS : ∀ S : Finset ι, indCoef x y S * indCoef x z S * s ^ S.card =
      (∏ i, α i) * ∏ i ∈ S, β i := by
    intro S
    unfold indCoef
    have hαprod : (∏ i, α i) = (1 / 2 : ℝ) ^ hammingDist x y * (1 / 2 : ℝ) ^ hammingDist x z := by
      rw [half_pow_dist_eq_prod, half_pow_dist_eq_prod, ← Finset.prod_mul_distrib]
    by_cases hy : ∀ i ∈ S, x i ≠ y i
    · by_cases hz : ∀ i ∈ S, x i ≠ z i
      · rw [if_pos hy, if_pos hz, hαprod]
        have : ∏ i ∈ S, β i = ∏ i ∈ S, (sg (x i) (y i) * sg (x i) (z i) * s) :=
          Finset.prod_congr rfl (fun i hi => if_pos ⟨hy i hi, hz i hi⟩)
        rw [this, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
        ring
      · rw [if_neg hz, mul_zero, zero_mul]
        push_neg at hz
        obtain ⟨i, hi, hzi⟩ := hz
        rw [Finset.prod_eq_zero hi (by simp [β, hzi]), mul_zero]
    · rw [if_neg hy, zero_mul, zero_mul]
      push_neg at hy
      obtain ⟨i, hi, hyi⟩ := hy
      rw [Finset.prod_eq_zero hi (by simp [β, hyi]), mul_zero]
  rw [Finset.sum_congr rfl (fun S _ => hS S), ← Finset.mul_sum]
  have h1 : ∑ S : Finset ι, ∏ i ∈ S, β i = ∏ i, (1 + β i) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
  rw [h1, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => by rw [← local_K s (x i) (y i) (z i)])

/-- Regrouping a sum over subsets by cardinality. -/
lemma sum_range_card_filter (f : Finset ι → ℝ) :
    ∑ j ∈ range (Fintype.card ι + 1), ∑ S ∈ (univ : Finset (Finset ι)).filter
      (fun S => S.card = j), f S = ∑ S : Finset ι, f S := by
  rw [Finset.sum_fiberwise_of_maps_to]
  intro S _
  simp only [Finset.mem_range]
  have := Finset.card_le_univ S
  omega

/-- `W_t(s)` as a sum over triples. -/
theorem W_eq_triple (C : Finset (ι → Fin 3)) (t s : ℝ) :
    Wpoly C t s = (1 / (C.card : ℝ)) * ∑ x ∈ C, ∑ y ∈ C.erase x, ∑ z ∈ C.erase x,
      Real.exp (t * (hammingDist x y - Fintype.card ι / 2)) *
      Real.exp (t * (hammingDist x z - Fintype.card ι / 2)) *
      ∏ i, Kloc s (x i) (y i) (z i) := by
  have h1 : ∀ j, wcoef C t j * s ^ j = (1 / (C.card : ℝ)) * ∑ x ∈ C,
      ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => S.card = j),
        gcoef C t x S ^ 2 * s ^ S.card := by
    intro j
    unfold wcoef
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rw [(Finset.mem_filter.1 hS).2]
  have h2 : Wpoly C t s = (1 / (C.card : ℝ)) * ∑ x ∈ C, ∑ S : Finset ι,
      gcoef C t x S ^ 2 * s ^ S.card := by
    unfold Wpoly
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact sum_range_card_filter _
  rw [h2]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  unfold gcoef
  simp_rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [← sum_indCoef_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S _ => by ring)

/-- `∑_{j ≤ n} binom(d, j) s^j = (1+s)^d` for `d ≤ n`. -/
lemma sum_choose_mul_pow {d n : ℕ} (hd : d ≤ n) (s : ℝ) :
    ∑ j ∈ range (n + 1), (d.choose j : ℝ) * s ^ j = (1 + s) ^ d := by
  rw [add_comm (1 : ℝ) s, add_pow]
  symm
  rw [show ∑ m ∈ range (d + 1), s ^ m * 1 ^ (d - m) * (d.choose m : ℝ) =
      ∑ m ∈ range (d + 1), (d.choose m : ℝ) * s ^ m by
    refine Finset.sum_congr rfl (fun m _ => by rw [one_pow]; ring)]
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  · intro j hj hj'
    simp only [Finset.mem_range] at hj hj'
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- Equation (4.3): `D_t(s) = (1/M) ∑_{x≠y} e^{2t(d-n/2)} 2^{-d} ((1+s)/2)^d`. -/
theorem D_eq (C : Finset (ι → Fin 3)) (t s : ℝ) :
    Dpoly C t s = (1 / (C.card : ℝ)) * ∑ x ∈ C, ∑ y ∈ C.erase x,
      Real.exp (2 * t * (hammingDist x y - Fintype.card ι / 2)) *
        (1 / 2 : ℝ) ^ hammingDist x y * ((1 + s) / 2) ^ hammingDist x y := by
  unfold Dpoly dcoef
  simp_rw [mul_assoc (1 / (C.card : ℝ)), Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hd : hammingDist x y ≤ Fintype.card ι := hammingDist_le_card_fintype
  have := sum_choose_mul_pow hd s
  calc ∑ j ∈ range (Fintype.card ι + 1), 1 / (C.card : ℝ) *
        (Real.exp (2 * t * (hammingDist x y - Fintype.card ι / 2)) *
          (1 / 4 : ℝ) ^ hammingDist x y * ((hammingDist x y).choose j : ℝ) * s ^ j)
      = 1 / (C.card : ℝ) * (Real.exp (2 * t * (hammingDist x y - Fintype.card ι / 2)) *
          (1 / 4 : ℝ) ^ hammingDist x y *
          ∑ j ∈ range (Fintype.card ι + 1), ((hammingDist x y).choose j : ℝ) * s ^ j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
    _ = _ := by
        rw [this, show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow]
        rw [show ((1 + s) / 2) ^ hammingDist x y = (1 / 2) ^ hammingDist x y *
          (1 + s) ^ hammingDist x y by rw [← mul_pow]; ring_nf]
        ring

lemma prod_Kloc_diag (s : ℝ) (x y : ι → Fin 3) :
    ∏ i, Kloc s (x i) (y i) (y i) =
      (1 / 2 : ℝ) ^ hammingDist x y * ((1 + s) / 2) ^ hammingDist x y := by
  rw [← mul_pow]
  have : ∀ i, Kloc s (x i) (y i) (y i) = if x i ≠ y i then (1 / 2 * ((1 + s) / 2)) else 1 := by
    intro i
    unfold Kloc
    by_cases h : x i = y i
    · simp [h]
    · simp only [h, false_and, if_false, true_and, if_true, ne_eq, not_false_eq_true]
      ring
  simp_rw [this]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

/-- (5.2): `W_t(s) - D_t(s)` is the sum over distinct triples. -/
theorem W_sub_D (C : Finset (ι → Fin 3)) (t s : ℝ) :
    Wpoly C t s - Dpoly C t s = (1 / (C.card : ℝ)) * ∑ x ∈ C, ∑ y ∈ C.erase x,
      ∑ z ∈ (C.erase x).erase y,
      Real.exp (t * (hammingDist x y - Fintype.card ι / 2)) *
      Real.exp (t * (hammingDist x z - Fintype.card ι / 2)) *
      ∏ i, Kloc s (x i) (y i) (z i) := by
  rw [W_eq_triple, D_eq, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [← Finset.add_sum_erase _ _ hy, prod_Kloc_diag, ← Real.exp_add]
  have : t * (hammingDist x y - Fintype.card ι / 2) + t * (hammingDist x y - Fintype.card ι / 2)
      = 2 * t * (hammingDist x y - Fintype.card ι / 2) := by ring
  rw [this]
  ring

/-- For distinct codewords of a trifferent code the product of local factors at `s = 1`
vanishes (there is a rainbow coordinate). -/
lemma prod_Kloc_one_eq_zero {C : Finset (ι → Fin 3)} (hC : IsTrifferent C)
    {x y z : ι → Fin 3} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : ∏ i, Kloc 1 (x i) (y i) (z i) = 0 := by
  obtain ⟨i, h1, h2, h3⟩ := hC x hx y hy z hz hxy hxz hyz
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  unfold Kloc
  simp [h1, h2, h3]

/-- (4.4), first half: `W_t(1) = D_t(1)`. -/
theorem W_one_eq_D_one {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) (t : ℝ) :
    Wpoly C t 1 = Dpoly C t 1 := by
  rw [← sub_eq_zero, W_sub_D]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun x hx => Finset.sum_eq_zero
    (fun y hy => Finset.sum_eq_zero (fun z hz => ?_))))
  have hy' := Finset.mem_erase.1 hy
  have hz' := Finset.mem_erase.1 hz
  have hz'' := Finset.mem_erase.1 hz'.2
  rw [prod_Kloc_one_eq_zero hC hx hy'.2 hz''.2 (Ne.symm hy'.1) (Ne.symm hz''.1)
    (Ne.symm hz'.1), mul_zero]

/-- (4.4), second half: `D_t(1) = L_C(2t)`. -/
theorem D_one (C : Finset (ι → Fin 3)) (t : ℝ) : Dpoly C t 1 = LC C (2 * t) := by
  rw [D_eq]
  unfold LC
  congr 1
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  norm_num
  ring

/-- (4.5): `W_t(0) ≥ L_C(t)²` (Jensen / Cauchy–Schwarz). -/
theorem wcoef_zero_ge {C : Finset (ι → Fin 3)} (hne : C.Nonempty) (t : ℝ) :
    LC C t ^ 2 ≤ wcoef C t 0 := by
  have hM : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have hfilt : (univ : Finset (Finset ι)).filter (fun S => S.card = 0) = {∅} := by
    ext S; simp [Finset.card_eq_zero]
  have hg : ∀ x, gcoef C t x ∅ = ∑ y ∈ C.erase x, (1 / 2 : ℝ) ^ hammingDist x y *
      Real.exp (t * (hammingDist x y - Fintype.card ι / 2)) := by
    intro x
    unfold gcoef indCoef
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, if_true,
      Finset.prod_empty, mul_one]
    ring
  unfold wcoef LC
  rw [hfilt]
  simp only [Finset.sum_singleton]
  simp_rw [← hg]
  rw [mul_pow, div_pow, one_pow]
  have hCS := sq_sum_le_card_mul_sum_sq (s := C) (f := fun x => gcoef C t x ∅)
  rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hM]
  nlinarith

end Trifferent
