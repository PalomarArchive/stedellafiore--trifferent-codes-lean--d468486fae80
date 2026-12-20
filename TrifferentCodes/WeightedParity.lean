module

public import TrifferentCodes.WeightedPairs
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Section 2.2: cancellation of signs, estimate `sign_bound`

* `sum_chi_dot`: character orthogonality on `(𝔽₂²)^m`;
* `fourth_moment`: `fourth_moment`, `∑_v F(v)⁴ ≤ 3 · 4^m |C|²`, from the fact that a nonzero pair sum
  determines the unordered pair;
* `neg_one_pow_rcount`: the parity identity `parity_identity`, `r(x,y,z) ≡ [x, y+z] + [y,z] (mod 2)`;
* `sum_pow_dist_moment`: `holder_distance`, `∑_{y ≠ z} 2^{-4d(y,z)/3} ≤ 2 (1 + 2^{-4/3})^m`;
* `lam`, `lam_pow_four`, `lam_le`, `lam_lt`: `lambda`, `λ = [9 (1 + 2^{-4/3})³]^{1/4} < 2.226 < 9/4`;
* `weighted_parity`: **`sign_bound`**, `|∑_{x,y,z distinct} a_x c_{y,z} 2^{-d(y,z)} (-1)^{r(x,y,z)}| ≤ 8 λ^m`.

Hölder's inequality is obtained from two applications of Cauchy–Schwarz, writing
`2^{-d} = e^{3d}` with `e = 2^{-1/3}`: `(∑ f e^{3d})⁴ ≤ (∑ f⁴)(∑ e^{4d})³`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Finset

namespace Trifferent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Characters on `G ι` -/

lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  have hcases (x : ZMod 2) : x = 0 ∨ x = 1 := by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero _
  have h0 : chi 0 = 1 := by simp [chi]
  have h1 : chi 1 = -1 := by simp [chi]
  rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
    simp only [zero_add, add_zero, h11, h0, h1, one_mul, mul_one, neg_mul_neg]

lemma chi_one : chi 1 = -1 := by simp [chi]

lemma chi_zero : chi 0 = 1 := by simp [chi]

lemma card_G : Fintype.card (G ι) = 4 ^ Fintype.card ι := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin, mul_comm, pow_mul]
  norm_num

/-- Character orthogonality: `∑_v (-1)^{w·v} = |G| [w = 0]`. -/
lemma sum_chi_dot (w : G ι) :
    ∑ v : G ι, chi (w ⬝ᵥ v) = if w = 0 then (4 : ℝ) ^ Fintype.card ι else 0 := by
  split_ifs with hw
  · subst hw
    simp only [zero_dotProduct, chi_zero, Finset.sum_const, Finset.card_univ, card_G,
      nsmul_eq_mul, mul_one]
    push_cast; ring
  · obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hw (funext h)
    have hwj : w j = 1 := by
      revert hj; generalize w j = a; intro hj; fin_cases a
      · exact absurd rfl hj
      · rfl
    set s : G ι := Pi.single j 1 with hs
    have hshift := Fintype.sum_equiv (Equiv.addRight s) (fun v => chi (w ⬝ᵥ (v + s)))
      (fun v => chi (w ⬝ᵥ v)) (fun v => rfl)
    have hneg : ∀ v : G ι, chi (w ⬝ᵥ (v + s)) = -chi (w ⬝ᵥ v) := by
      intro v
      rw [dotProduct_add, chi_add, hs, dotProduct_single, hwj, mul_one, chi_one, mul_neg_one]
    simp_rw [hneg, Finset.sum_neg_distrib] at hshift
    linarith

/-! ### The fourth moment -/

/-- The (unnormalized, real-weighted) Fourier transform `F_a(v) = ∑_{x ∈ C} a_x (-1)^{[x,v]}`. -/
noncomputable def Fa (C : Finset (ι → Fin 3)) (a : (ι → Fin 3) → ℝ) (v : G ι) : ℝ :=
  ∑ x ∈ C, a x * chi (emb enc x ⬝ᵥ v)

lemma emb_add_self (x : ι → Fin 3) (E : Fin 3 → Fin 2 → ZMod 2) : emb E x + emb E x = 0 := by
  funext p
  exact CharTwo.add_self_eq_zero _

lemma G_add_eq_zero_iff (u v : G ι) : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    have : u + v + v = v := by rw [h, zero_add]
    rwa [add_assoc, show v + v = 0 from funext (fun p => CharTwo.add_self_eq_zero _),
      add_zero] at this
  · rintro rfl; exact funext (fun p => CharTwo.add_self_eq_zero _)

lemma card_filter_diag (C : Finset (ι → Fin 3)) :
    ((C ×ˢ C).filter (fun q => q.1 = q.2)).card = C.card := by
  rw [← Finset.diag_eq_filter]
  exact Finset.diag_card C

lemma Fa_sq (C : Finset (ι → Fin 3)) (a : (ι → Fin 3) → ℝ) (v : G ι) :
    Fa C a v ^ 2 = ∑ p ∈ C ×ˢ C, a p.1 * a p.2 * chi ((emb enc p.1 + emb enc p.2) ⬝ᵥ v) := by
  unfold Fa
  rw [sq, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [add_dotProduct, chi_add]
  ring

/-- Number of pairs with a given sum is at most `2` off the diagonal (Sidon), and the
diagonal pairs all have sum zero. -/
lemma card_sum_eq_le {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) (p : (ι → Fin 3) × (ι → Fin 3))
    (hp : p ∈ C ×ˢ C) :
    (((C ×ˢ C).filter (fun q => emb enc q.1 + emb enc q.2 = emb enc p.1 + emb enc p.2)).card : ℝ)
      ≤ if p.1 = p.2 then (C.card : ℝ) else 2 := by
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
  split_ifs with hpp
  · -- the sum is zero, so `q` is diagonal
    have hsub : (C ×ˢ C).filter (fun q => emb enc q.1 + emb enc q.2 = emb enc p.1 + emb enc p.2)
        ⊆ (C ×ˢ C).filter (fun q => q.1 = q.2) := by
      intro q hq
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨hq.1, ?_⟩
      have h0 : emb enc q.1 + emb enc q.2 = 0 := by rw [hq.2, hpp, emb_add_self]
      exact emb_injective goodEnc_enc ((G_add_eq_zero_iff _ _).1 h0)
    have := Finset.card_le_card hsub
    have hd : ((C ×ˢ C).filter (fun q => q.1 = q.2)).card = C.card := card_filter_diag C
    rw [hd] at this
    exact_mod_cast this
  · have hsub : (C ×ˢ C).filter (fun q => emb enc q.1 + emb enc q.2 = emb enc p.1 + emb enc p.2)
        ⊆ {p, (p.2, p.1)} := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨⟨hq1, hq2⟩, hqe⟩ := hq
      rcases sidon goodEnc_enc hC hp1 hp2 hq1 hq2 hpp hqe.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [Prod.ext_iff, h1, h2]
      · simp [Prod.ext_iff, h1, h2]
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two

/-- **Fourth moment (`fourth_moment`).** `∑_{v ∈ G_m} F_a(v)^4 ≤ 3 · 4^m M²`. -/
theorem fourth_moment {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) (a : (ι → Fin 3) → ℝ)
    (ha : ∀ x, |a x| ≤ 1) :
    ∑ v : G ι, Fa C a v ^ 4 ≤ 3 * 4 ^ Fintype.card ι * (C.card : ℝ) ^ 2 := by
  set b : (ι → Fin 3) × (ι → Fin 3) → ℝ := fun p => a p.1 * a p.2 with hb
  set s : (ι → Fin 3) × (ι → Fin 3) → G ι := fun p => emb enc p.1 + emb enc p.2 with hs
  have hb1 : ∀ p, |b p| ≤ 1 := by
    intro p; rw [hb, abs_mul]
    exact mul_le_one₀ (ha _) (abs_nonneg _) (ha _)
  have h4 : ∀ v, Fa C a v ^ 4 = ∑ p ∈ C ×ˢ C, ∑ q ∈ C ×ˢ C, b p * b q * chi ((s p + s q) ⬝ᵥ v) := by
    intro v
    rw [show Fa C a v ^ 4 = (Fa C a v ^ 2) ^ 2 by ring, Fa_sq, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    simp only [hb, hs, add_dotProduct, chi_add]
    ring
  simp_rw [h4]
  rw [Finset.sum_comm]
  have h5 : ∀ p ∈ C ×ˢ C, ∑ v : G ι, ∑ q ∈ C ×ˢ C, b p * b q * chi ((s p + s q) ⬝ᵥ v) ≤
      4 ^ Fintype.card ι * (if p.1 = p.2 then (C.card : ℝ) else 2) := by
    intro p hp
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_chi_dot, G_add_eq_zero_iff]
    calc ∑ q ∈ C ×ˢ C, b p * b q * (if s p = s q then (4 : ℝ) ^ Fintype.card ι else 0)
        ≤ ∑ q ∈ C ×ˢ C, (if s q = s p then (4 : ℝ) ^ Fintype.card ι else 0) := by
          refine Finset.sum_le_sum (fun q _ => ?_)
          by_cases hpq : s p = s q
          · rw [if_pos hpq, if_pos hpq.symm]
            have : b p * b q ≤ 1 := by
              have := abs_le.1 (by rw [abs_mul]; exact mul_le_one₀ (hb1 p) (abs_nonneg _) (hb1 q) :
                |b p * b q| ≤ 1)
              exact this.2
            have h4p : (0 : ℝ) ≤ 4 ^ Fintype.card ι := by positivity
            nlinarith
          · rw [if_neg hpq, if_neg (Ne.symm hpq), mul_zero]
      _ = 4 ^ Fintype.card ι * ((C ×ˢ C).filter (fun q => s q = s p)).card := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ 4 ^ Fintype.card ι * (if p.1 = p.2 then (C.card : ℝ) else 2) := by
          gcongr
          exact card_sum_eq_le hC p hp
  calc ∑ p ∈ C ×ˢ C, ∑ v : G ι, ∑ q ∈ C ×ˢ C, b p * b q * chi ((s p + s q) ⬝ᵥ v)
      ≤ ∑ p ∈ C ×ˢ C, 4 ^ Fintype.card ι * (if p.1 = p.2 then (C.card : ℝ) else 2) :=
        Finset.sum_le_sum h5
    _ ≤ ∑ p ∈ C ×ˢ C, 4 ^ Fintype.card ι * ((if p.1 = p.2 then (C.card : ℝ) else 0) + 2) := by
        gcongr with p hp
        split_ifs <;> linarith
    _ = 4 ^ Fintype.card ι * (C.card * C.card + 2 * (C.card * C.card)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
          Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_product]
        rw [card_filter_diag C]
        push_cast; ring
    _ = 3 * 4 ^ Fintype.card ι * (C.card : ℝ) ^ 2 := by ring

/-- Each vector is a sum `y + z` of distinct codewords (under `emb encSw`) for at most two
ordered pairs, so `∑_{y ≠ z} g(y + z) ≤ 2 ∑_v g(v)` for `g ≥ 0`. -/
lemma sum_offDiag_le {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) (g : G ι → ℝ)
    (hg : ∀ v, 0 ≤ g v) :
    ∑ y ∈ C, ∑ z ∈ C.erase y, g (emb encSw y + emb encSw z) ≤ 2 * ∑ v : G ι, g v := by
  set P := (C ×ˢ C).filter (fun p => p.1 ≠ p.2) with hP
  have e1 : ∑ y ∈ C, ∑ z ∈ C.erase y, g (emb encSw y + emb encSw z) =
      ∑ p ∈ P, g (emb encSw p.1 + emb encSw p.2) := by
    rw [hP, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.filter_ne' C y, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun z _ => by simp only [ne_comm])
  rw [e1, ← Finset.sum_fiberwise P (fun p => emb encSw p.1 + emb encSw p.2)
    (fun p => g (emb encSw p.1 + emb encSw p.2)), Finset.mul_sum]
  refine Finset.sum_le_sum (fun v _ => ?_)
  rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const,
    nsmul_eq_mul, mul_comm]
  rw [mul_comm (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (hg v)
  set F := P.filter (fun p => emb encSw p.1 + emb encSw p.2 = v) with hF
  rcases F.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h]; norm_num
  · rw [hF, Finset.mem_filter, hP, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨⟨hp1, hp2⟩, hpne⟩, hpv⟩ := hp
    have hsub : F ⊆ {p, (p.2, p.1)} := by
      intro q hq
      rw [hF, Finset.mem_filter, hP, Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨⟨⟨hq1, hq2⟩, -⟩, hqv⟩ := hq
      rcases sidon goodEnc_encSw hC hp1 hp2 hq1 hq2 hpne (hpv.trans hqv.symm) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [Prod.ext_iff, h1, h2]
      · simp [Prod.ext_iff, h1, h2]
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two

/-! ### The triple parity identity -/

/-- `r(x,y,z)`: the number of trifferent coordinates of a triple. -/
def rcount (x y z : ι → Fin 3) : ℕ :=
  (univ.filter (fun i => x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i)).card

lemma neg_one_pow_card_filter (p : ι → Prop) [DecidablePred p] :
    (-1 : ℝ) ^ (univ.filter p).card = ∏ i, (if p i then (-1 : ℝ) else 1) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

lemma local_parity (a b c : Fin 3) :
    (if a ≠ b ∧ a ≠ c ∧ b ≠ c then (-1 : ℝ) else 1) =
      (if b ≠ c then -1 else 1) * ((if a ≠ b then -1 else 1) * (if a ≠ c then -1 else 1)) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num

/-- **(3.2)** `(-1)^{r(x,y,z)} = (-1)^{d(y,z)} (-1)^{d(x,y) + d(x,z)}`. -/
theorem neg_one_pow_rcount (x y z : ι → Fin 3) :
    (-1 : ℝ) ^ rcount x y z =
      (-1 : ℝ) ^ hammingDist y z * (-1 : ℝ) ^ (hammingDist x y + hammingDist x z) := by
  unfold rcount hammingDist
  rw [pow_add, neg_one_pow_card_filter, neg_one_pow_card_filter, neg_one_pow_card_filter,
    neg_one_pow_card_filter, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => local_parity _ _ _)

lemma neg_one_pow_dist_add (x y z : ι → Fin 3) :
    (-1 : ℝ) ^ (hammingDist x y + hammingDist x z) =
      chi (emb enc x ⬝ᵥ (emb encSw y + emb encSw z)) := by
  rw [dotProduct_add, emb_dot, emb_dot, hammingDist_comm y x, hammingDist_comm z x,
    ← Nat.cast_add, chi_natCast]

/-! ### Estimate `sign_bound` -/

/-- `e = 2^{-1/3}`, so that `2^{-d} = e^{3d}`. -/
noncomputable def ecb : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 3)

lemma ecb_nonneg : 0 ≤ ecb := by unfold ecb; positivity

lemma ecb_cube : ecb ^ 3 = 1 / 2 := by
  unfold ecb
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma ecb_four_lt : ecb ^ 4 < 2 / 5 := by
  have h12 : (ecb ^ 4) ^ 3 = 1 / 16 := by
    rw [← pow_mul, show 4 * 3 = 3 * 4 by rfl, pow_mul, ecb_cube]; norm_num
  have h : (ecb ^ 4) ^ 3 < (2 / 5 : ℝ) ^ 3 := by rw [h12]; norm_num
  exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) h

lemma sum_erase_erase_ite (C : Finset (ι → Fin 3)) (x y : ι → Fin 3) (f : (ι → Fin 3) → ℝ) :
    ∑ z ∈ (C.erase x).erase y, f z = ∑ z ∈ C, if z ≠ x ∧ z ≠ y then f z else 0 := by
  rw [← Finset.filter_ne' C x, ← Finset.filter_ne' _ y, Finset.filter_filter, Finset.sum_filter]

lemma sum_erase_ite (C : Finset (ι → Fin 3)) (x : ι → Fin 3) (f : (ι → Fin 3) → ℝ) :
    ∑ z ∈ C.erase x, f z = ∑ z ∈ C, if z ≠ x then f z else 0 := by
  rw [← Finset.filter_ne' C x, Finset.sum_filter]

/-- Reordering a sum over distinct triples. -/
lemma sum_triple_reorder (C : Finset (ι → Fin 3)) (F : (ι → Fin 3) → (ι → Fin 3) → (ι → Fin 3) → ℝ) :
    ∑ x ∈ C, ∑ y ∈ C.erase x, ∑ z ∈ (C.erase x).erase y, F x y z =
      ∑ y ∈ C, ∑ z ∈ C.erase y, ∑ x ∈ (C.erase y).erase z, F x y z := by
  have L : ∑ x ∈ C, ∑ y ∈ C.erase x, ∑ z ∈ (C.erase x).erase y, F x y z =
      ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C,
        if y ≠ x ∧ z ≠ x ∧ z ≠ y then F x y z else 0 := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [sum_erase_ite]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [sum_erase_erase_ite]
    by_cases hy : y ≠ x
    · rw [if_pos hy]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases hz : z ≠ x ∧ z ≠ y
      · rw [if_pos hz, if_pos ⟨hy, hz⟩]
      · rw [if_neg hz, if_neg (fun h => hz h.2)]
    · rw [if_neg hy]
      exact (Finset.sum_eq_zero (fun z _ => if_neg (fun h => hy h.1))).symm
  have R : ∑ y ∈ C, ∑ z ∈ C.erase y, ∑ x ∈ (C.erase y).erase z, F x y z =
      ∑ y ∈ C, ∑ z ∈ C, ∑ x ∈ C,
        if y ≠ x ∧ z ≠ x ∧ z ≠ y then F x y z else 0 := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [sum_erase_ite]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [sum_erase_erase_ite]
    by_cases hz : z ≠ y
    · rw [if_pos hz]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : x ≠ y ∧ x ≠ z
      · rw [if_pos hx, if_pos ⟨Ne.symm hx.1, Ne.symm hx.2, hz⟩]
      · rw [if_neg hx, if_neg (fun h => hx ⟨Ne.symm h.1, Ne.symm h.2.1⟩)]
    · rw [if_neg hz]
      exact (Finset.sum_eq_zero (fun x _ => if_neg (fun h => hz h.2.2))).symm
  rw [L, R, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_comm]

/-- Ordered pairs of distinct elements. -/
def offD (C : Finset (ι → Fin 3)) : Finset ((ι → Fin 3) × (ι → Fin 3)) :=
  (C ×ˢ C).filter (fun p => p.1 ≠ p.2)

/-- A double sum over distinct pairs as a sum over `offD`. -/
lemma sum_erase_eq_offDiag (C : Finset (ι → Fin 3)) (g : (ι → Fin 3) → (ι → Fin 3) → ℝ) :
    ∑ y ∈ C, ∑ z ∈ C.erase y, g y z = ∑ p ∈ offD C, g p.1 p.2 := by
  rw [offD, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [sum_erase_ite]
  exact Finset.sum_congr rfl (fun z _ => by simp only [ne_comm])

/-- The Hölder step: `(∑ f e^{3d})⁴ ≤ (∑ f⁴)(∑ e^{4d})³`, by two applications of
Cauchy–Schwarz. -/
lemma holder_four {α : Type*} (s : Finset α) (f : α → ℝ) (d : α → ℕ) (e : ℝ) (he : 0 ≤ e)
    (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ s, f i * (e ^ d i) ^ 3) ^ 4 ≤
      (∑ i ∈ s, f i ^ 4) * (∑ i ∈ s, (e ^ d i) ^ 4) ^ 3 := by
  set g : α → ℝ := fun i => e ^ d i with hg
  have hg0 : ∀ i, 0 ≤ g i := fun i => pow_nonneg he _
  have cs1 : (∑ i ∈ s, f i * g i ^ 3) ^ 2 ≤ (∑ i ∈ s, f i ^ 2 * g i ^ 2) * ∑ i ∈ s, g i ^ 4 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => f i * g i) (fun i => g i ^ 2)
    convert this using 2
    · exact Finset.sum_congr rfl (fun i _ => by ring)
    · exact Finset.sum_congr rfl (fun i _ => by ring)
    · exact Finset.sum_congr rfl (fun i _ => by ring)
  have cs2 : (∑ i ∈ s, f i ^ 2 * g i ^ 2) ^ 2 ≤ (∑ i ∈ s, f i ^ 4) * ∑ i ∈ s, g i ^ 4 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => f i ^ 2) (fun i => g i ^ 2)
    convert this using 2
    · exact Finset.sum_congr rfl (fun i _ => by ring)
    · exact Finset.sum_congr rfl (fun i _ => by ring)
  have hA : 0 ≤ ∑ i ∈ s, f i ^ 2 * g i ^ 2 := Finset.sum_nonneg (fun i _ => by positivity)
  have hB : 0 ≤ ∑ i ∈ s, g i ^ 4 := Finset.sum_nonneg (fun i _ => by positivity)
  have hS : 0 ≤ (∑ i ∈ s, f i * g i ^ 3) ^ 2 := sq_nonneg _
  calc (∑ i ∈ s, f i * g i ^ 3) ^ 4 = ((∑ i ∈ s, f i * g i ^ 3) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, f i ^ 2 * g i ^ 2) * ∑ i ∈ s, g i ^ 4) ^ 2 := pow_le_pow_left₀ hS cs1 2
    _ = (∑ i ∈ s, f i ^ 2 * g i ^ 2) ^ 2 * (∑ i ∈ s, g i ^ 4) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, f i ^ 4) * ∑ i ∈ s, g i ^ 4) * (∑ i ∈ s, g i ^ 4) ^ 2 :=
        mul_le_mul_of_nonneg_right cs2 (sq_nonneg _)
    _ = (∑ i ∈ s, f i ^ 4) * (∑ i ∈ s, g i ^ 4) ^ 3 := by ring

/-- The distance moment with `c = e^4 = 2^{-4/3}`: `∑_{y ≠ z} c^{d(y,z)} ≤ 2 (1 + c)^m`. -/
lemma sum_pow_dist_moment {C : Finset (ι → Fin 3)} (hC : IsTrifferent C) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1 / 2) :
    ∑ y ∈ C, ∑ z ∈ C.erase y, c ^ hammingDist y z ≤ 2 * (1 + c) ^ Fintype.card ι := by
  have h1c : 0 < 1 + c := by linarith
  have hu0 : 0 ≤ c / (1 + c) := div_nonneg hc0 h1c.le
  have hu1 : c / (1 + c) ≤ 1 / 3 := by rw [div_le_iff₀ h1c]; linarith
  have h := sum_pair_weight_le hC hu0 hu1
  have e : ∀ y z : ι → Fin 3, (1 - c / (1 + c)) ^ (Fintype.card ι - hammingDist y z) *
      (c / (1 + c)) ^ hammingDist y z = c ^ hammingDist y z / (1 + c) ^ Fintype.card ι := by
    intro y z
    have hd : hammingDist y z ≤ Fintype.card ι := hammingDist_le_card_fintype
    have e1 : 1 - c / (1 + c) = 1 / (1 + c) := by field_simp; ring
    rw [e1, div_pow, div_pow, one_pow, ← Nat.sub_add_cancel hd, pow_add, Nat.sub_add_cancel hd]
    field_simp
  simp_rw [e, ← Finset.sum_div] at h
  rwa [div_le_iff₀ (by positivity)] at h

/-- `2^{-4/3} < 0.397`, by cubing: `(2^{-4/3})³ = 1/16 < 0.397³`. -/
lemma ecb_four_lt' : ecb ^ 4 < 397 / 1000 := by
  have h12 : (ecb ^ 4) ^ 3 = 1 / 16 := by
    rw [← pow_mul, show 4 * 3 = 3 * 4 by rfl, pow_mul, ecb_cube]; norm_num
  have h : (ecb ^ 4) ^ 3 < (397 / 1000 : ℝ) ^ 3 := by rw [h12]; norm_num
  exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) h

/-- The base of the sign estimate: `λ = [9 (1 + 2^{-4/3})³]^{1/4}`. -/
noncomputable def lam : ℝ := (9 * (1 + ecb ^ 4) ^ 3) ^ ((1 : ℝ) / 4)

lemma lam_pos : 0 < lam := by
  unfold lam
  have : 0 ≤ ecb ^ 4 := pow_nonneg ecb_nonneg 4
  positivity

lemma lam_pow_four : lam ^ 4 = 9 * (1 + ecb ^ 4) ^ 3 := by
  unfold lam
  have : 0 ≤ ecb ^ 4 := pow_nonneg ecb_nonneg 4
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- `3/2 ≤ λ`. -/
lemma lam_ge : (3 / 2 : ℝ) ≤ lam := by
  have h0 : 0 ≤ ecb ^ 4 := pow_nonneg ecb_nonneg 4
  have h1 : (1 : ℝ) ≤ (1 + ecb ^ 4) ^ 3 := one_le_pow₀ (by linarith)
  have h : (3 / 2 : ℝ) ^ 4 ≤ lam ^ 4 := by rw [lam_pow_four]; nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num) lam_pos.le h

/-- `λ < 2.226 < 9/4 = (3/2)²`, using `9 (1.397)³ < 2.226⁴`. -/
lemma lam_le : lam ≤ 2226 / 1000 := by
  have h0 : 0 ≤ ecb ^ 4 := pow_nonneg ecb_nonneg 4
  have h1 : (1 + ecb ^ 4) ^ 3 ≤ (1397 / 1000 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith [ecb_four_lt']) 3
  have h : lam ^ 4 ≤ (2226 / 1000 : ℝ) ^ 4 := by
    rw [lam_pow_four]
    calc 9 * (1 + ecb ^ 4) ^ 3 ≤ 9 * (1397 / 1000 : ℝ) ^ 3 := by linarith
      _ ≤ (2226 / 1000 : ℝ) ^ 4 := by norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h

lemma lam_lt : lam < 9 / 4 := lt_of_le_of_lt lam_le (by norm_num)

lemma lambda_bound : 9 * (1 + ecb ^ 4) ^ 3 ≤ lam ^ 4 := by rw [lam_pow_four]

set_option maxHeartbeats 1600000 in
/-- **Estimate `sign_bound` (cancellation of signs).** For a trifferent code `C ⊆ {0,1,2}^m` and real weights
`|a_x|, |c_{y,z}| ≤ 1`,
`|∑_{x,y,z distinct} a_x c_{y,z} 2^{-d(y,z)} (-1)^{r(x,y,z)}| ≤ 8 λ^m`,
`λ = [9(1 + 2^{-4/3})³]^{1/4} < (3/2)²` — the estimate `sign_bound` of the paper. -/
theorem weighted_parity {C : Finset (ι → Fin 3)} (hC : IsTrifferent C)
    (a : (ι → Fin 3) → ℝ) (c : (ι → Fin 3) → (ι → Fin 3) → ℝ)
    (ha : ∀ x, |a x| ≤ 1) (hc : ∀ y z, |c y z| ≤ 1) :
    |∑ x ∈ C, ∑ y ∈ C.erase x, ∑ z ∈ (C.erase x).erase y,
      a x * c y z * (1 / 2 : ℝ) ^ hammingDist y z * (-1 : ℝ) ^ rcount x y z| ≤
      8 * lam ^ Fintype.card ι := by
  set m := Fintype.card ι with hm
  set M := (C.card : ℝ) with hM
  set v : (ι → Fin 3) → (ι → Fin 3) → G ι := fun y z => emb encSw y + emb encSw z with hv
  -- reorder and factor
  rw [sum_triple_reorder]
  have hinner : ∀ y ∈ C, ∀ z ∈ C.erase y,
      ∑ x ∈ (C.erase y).erase z, a x * c y z * (1 / 2 : ℝ) ^ hammingDist y z *
        (-1 : ℝ) ^ rcount x y z =
      c y z * (1 / 2 : ℝ) ^ hammingDist y z * (-1 : ℝ) ^ hammingDist y z *
        (Fa C a (v y z) - a y * chi (emb enc y ⬝ᵥ v y z) - a z * chi (emb enc z ⬝ᵥ v y z)) := by
    intro y hy z hz
    have hz' := Finset.mem_erase.1 hz
    have e1 : ∀ x, a x * c y z * (1 / 2 : ℝ) ^ hammingDist y z * (-1 : ℝ) ^ rcount x y z =
        c y z * (1 / 2 : ℝ) ^ hammingDist y z * (-1 : ℝ) ^ hammingDist y z *
          (a x * chi (emb enc x ⬝ᵥ v y z)) := by
      intro x
      rw [neg_one_pow_rcount, neg_one_pow_dist_add]
      ring
    simp_rw [e1]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_erase_eq_sub (Finset.mem_erase.2 ⟨hz'.1, hz'.2⟩),
      Finset.sum_erase_eq_sub hy]
    rfl
  rw [Finset.sum_congr rfl (fun y hy => Finset.sum_congr rfl (fun z hz => hinner y hy z hz))]
  -- triangle inequality, using `distance_zero` for the two added terms
  set f : (ι → Fin 3) → (ι → Fin 3) → ℝ := fun y z => |Fa C a (v y z)| with hf
  have hstep2 : |∑ y ∈ C, ∑ z ∈ C.erase y,
      c y z * (1 / 2 : ℝ) ^ hammingDist y z * (-1 : ℝ) ^ hammingDist y z *
        (Fa C a (v y z) - a y * chi (emb enc y ⬝ᵥ v y z) - a z * chi (emb enc z ⬝ᵥ v y z))| ≤
      ∑ y ∈ C, ∑ z ∈ C.erase y, f y z * (1 / 2 : ℝ) ^ hammingDist y z + 2 * M := by
    have hanch : ∑ y ∈ C, ∑ z ∈ C.erase y, (1 / 2 : ℝ) ^ hammingDist y z ≤ M := by
      calc ∑ y ∈ C, ∑ z ∈ C.erase y, (1 / 2 : ℝ) ^ hammingDist y z ≤ ∑ y ∈ C, (1 : ℝ) :=
            Finset.sum_le_sum (fun y hy => anchored hC hy)
        _ = M := by simp [hM]
    calc _ ≤ ∑ y ∈ C, ∑ z ∈ C.erase y, (f y z * (1 / 2 : ℝ) ^ hammingDist y z +
          2 * (1 / 2 : ℝ) ^ hammingDist y z) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun y _ => ?_))
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun z _ => ?_))
          have hsgn : |(-1 : ℝ) ^ hammingDist y z| = 1 := by simp
          have hhalf : |(1 / 2 : ℝ) ^ hammingDist y z| = (1 / 2) ^ hammingDist y z :=
            abs_of_nonneg (by positivity)
          rw [abs_mul, abs_mul, abs_mul, hsgn, hhalf, mul_one]
          have h1 : |Fa C a (v y z) - a y * chi (emb enc y ⬝ᵥ v y z) -
              a z * chi (emb enc z ⬝ᵥ v y z)| ≤ f y z + 2 := by
            have ey : |a y * chi (emb enc y ⬝ᵥ v y z)| ≤ 1 := by
              rw [abs_mul, abs_chi, mul_one]; exact ha y
            have ez : |a z * chi (emb enc z ⬝ᵥ v y z)| ≤ 1 := by
              rw [abs_mul, abs_chi, mul_one]; exact ha z
            calc _ ≤ |Fa C a (v y z) - a y * chi (emb enc y ⬝ᵥ v y z)| +
                  |a z * chi (emb enc z ⬝ᵥ v y z)| := abs_sub _ _
              _ ≤ |Fa C a (v y z)| + |a y * chi (emb enc y ⬝ᵥ v y z)| +
                  |a z * chi (emb enc z ⬝ᵥ v y z)| := by
                  gcongr; exact abs_sub _ _
              _ ≤ f y z + 2 := by rw [hf]; linarith
          have hcz := hc y z
          have hp : (0 : ℝ) ≤ (1 / 2) ^ hammingDist y z := by positivity
          have hf0 : 0 ≤ f y z := abs_nonneg _
          calc |c y z| * (1 / 2) ^ hammingDist y z * |Fa C a (v y z) -
                a y * chi (emb enc y ⬝ᵥ v y z) - a z * chi (emb enc z ⬝ᵥ v y z)|
              ≤ 1 * (1 / 2) ^ hammingDist y z * (f y z + 2) := by gcongr
            _ = _ := by ring
      _ = ∑ y ∈ C, ∑ z ∈ C.erase y, f y z * (1 / 2 : ℝ) ^ hammingDist y z +
          2 * ∑ y ∈ C, ∑ z ∈ C.erase y, (1 / 2 : ℝ) ^ hammingDist y z := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ _ := by linarith
  refine hstep2.trans ?_
  -- the Hölder bound for the main term
  set S1 := ∑ y ∈ C, ∑ z ∈ C.erase y, f y z * (1 / 2 : ℝ) ^ hammingDist y z with hS1
  have hS1_eq : S1 = ∑ p ∈ offD C, f p.1 p.2 * (ecb ^ hammingDist p.1 p.2) ^ 3 := by
    rw [hS1, sum_erase_eq_offDiag C (fun y z => f y z * (1 / 2 : ℝ) ^ hammingDist y z)]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← pow_mul, mul_comm (hammingDist p.1 p.2) 3, pow_mul, ecb_cube]
  have hH := holder_four (offD C) (fun p => f p.1 p.2) (fun p => hammingDist p.1 p.2) ecb
    ecb_nonneg (fun p => abs_nonneg _)
  rw [← hS1_eq] at hH
  -- the fourth-power sum
  have hF4 : ∑ p ∈ offD C, f p.1 p.2 ^ 4 ≤ 6 * 4 ^ m * M ^ 2 := by
    rw [← sum_erase_eq_offDiag C (fun y z => f y z ^ 4)]
    have e4 : ∀ y z, f y z ^ 4 = Fa C a (v y z) ^ 4 := by
      intro y z; rw [hf]; simp only; rw [pow_abs, abs_of_nonneg (by positivity)]
    simp_rw [e4]
    calc ∑ y ∈ C, ∑ z ∈ C.erase y, Fa C a (v y z) ^ 4 ≤ 2 * ∑ w : G ι, Fa C a w ^ 4 :=
          sum_offDiag_le hC (fun w => Fa C a w ^ 4) (fun w => by positivity)
      _ ≤ 2 * (3 * 4 ^ m * M ^ 2) := by gcongr; exact fourth_moment hC a ha
      _ = 6 * 4 ^ m * M ^ 2 := by ring
  -- the distance moment
  have hD : ∑ p ∈ offD C, (ecb ^ hammingDist p.1 p.2) ^ 4 ≤ 2 * (1 + ecb ^ 4) ^ m := by
    rw [← sum_erase_eq_offDiag C (fun y z => (ecb ^ hammingDist y z) ^ 4)]
    have e5 : ∀ y z : ι → Fin 3, (ecb ^ hammingDist y z) ^ 4 = (ecb ^ 4) ^ hammingDist y z := by
      intro y z; rw [← pow_mul, ← pow_mul, mul_comm]
    simp_rw [e5]
    exact sum_pow_dist_moment hC (pow_nonneg ecb_nonneg 4) (by linarith [ecb_four_lt])
  -- the code size
  have hMle : M ≤ 2 * (3 / 2 : ℝ) ^ m := card_le hC
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hS10 : 0 ≤ S1 := by
    rw [hS1]; exact Finset.sum_nonneg (fun y _ => Finset.sum_nonneg (fun z _ =>
      mul_nonneg (abs_nonneg _) (by positivity)))
  set Λ := lam with hΛ
  have hΛ0 : 0 ≤ Λ := lam_pos.le
  have hS1bound : S1 ≤ 4 * Λ ^ m := by
    have hD0 : 0 ≤ ∑ p ∈ offD C, (ecb ^ hammingDist p.1 p.2) ^ 4 :=
      Finset.sum_nonneg (fun p _ => by positivity)
    have hc4 : 0 ≤ 1 + ecb ^ 4 := by positivity
    have h1 : S1 ^ 4 ≤ (6 * 4 ^ m * M ^ 2) * (2 * (1 + ecb ^ 4) ^ m) ^ 3 := by
      refine hH.trans (mul_le_mul hF4 (pow_le_pow_left₀ hD0 hD 3) (pow_nonneg hD0 3) ?_)
      positivity
    have h2 : M ^ 2 ≤ 4 * (9 / 4 : ℝ) ^ m := by
      have := pow_le_pow_left₀ hM0 hMle 2
      calc M ^ 2 ≤ (2 * (3 / 2 : ℝ) ^ m) ^ 2 := this
        _ = 4 * (9 / 4 : ℝ) ^ m := by rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
    have h3 : (6 * 4 ^ m * M ^ 2) * (2 * (1 + ecb ^ 4) ^ m) ^ 3 ≤
        192 * (9 * (1 + ecb ^ 4) ^ 3) ^ m := by
      have e : (6 * 4 ^ m * (4 * (9 / 4 : ℝ) ^ m)) * (2 * (1 + ecb ^ 4) ^ m) ^ 3 =
          192 * (9 * (1 + ecb ^ 4) ^ 3) ^ m := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm m 3, pow_mul]
        rw [show (9 : ℝ) ^ m = 4 ^ m * (9 / 4) ^ m by rw [← mul_pow]; norm_num]
        ring
      rw [← e]
      gcongr
    have h4 : (9 * (1 + ecb ^ 4) ^ 3) ^ m ≤ (Λ ^ 4) ^ m :=
      pow_le_pow_left₀ (by positivity) lambda_bound m
    have h5 : S1 ^ 4 ≤ (4 * Λ ^ m) ^ 4 := by
      calc S1 ^ 4 ≤ 192 * (9 * (1 + ecb ^ 4) ^ 3) ^ m := h1.trans h3
        _ ≤ 192 * (Λ ^ 4) ^ m := by gcongr
        _ ≤ 256 * (Λ ^ 4) ^ m := by gcongr; norm_num
        _ = (4 * Λ ^ m) ^ 4 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m 4]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h5
  have h32 : (3 / 2 : ℝ) ^ m ≤ Λ ^ m := pow_le_pow_left₀ (by norm_num) lam_ge m
  linarith

end Trifferent
