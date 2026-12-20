module

public import TrifferentCodes.Basic

@[expose] public section

/-!
# The binary embedding

Section 2 (second part): identify the ternary alphabet with the three nonzero vectors of
`𝔽₂²`, so that words of length `n` become vectors in `G = 𝔽₂^{ι × Fin 2}`.

* `GoodEnc E`: the properties of an encoding `E : Fin 3 → 𝔽₂²` that we use. Both the
  standard encoding `enc` and its coordinate swap `encSw` are good.
* `emb_dot`: the alternating pairing `[x,y] = ∑ (x_{i1} y_{i2} + x_{i2} y_{i1})` is realized
  as the dot product `emb enc y ⬝ᵥ emb encSw x`, and it equals `d(x,y) mod 2` — (2.3).
* `sidon`: a nonzero sum of two words determines the unordered pair (used in `fourth_moment`).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Finset

namespace Trifferent

instance fact_prime_two' : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Properties of an encoding of `{0,1,2}` by vectors of `𝔽₂²` that are used below. -/
structure GoodEnc (E : Fin 3 → Fin 2 → ZMod 2) : Prop where
  inj : Function.Injective E
  ne_zero : ∀ a, E a ≠ 0
  sum_three : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → E a + E b + E c = 0
  cover : ∀ w : Fin 2 → ZMod 2,
    w = 0 ∨ w = E 1 - E 0 ∨ w = E 2 - E 0 ∨ w = (E 1 - E 0) + (E 2 - E 0)

/-- The standard encoding `0 ↦ (0,1)`, `1 ↦ (1,0)`, `2 ↦ (1,1)`. -/
def enc : Fin 3 → Fin 2 → ZMod 2 := ![![0, 1], ![1, 0], ![1, 1]]

/-- The swapped encoding (coordinates of `𝔽₂²` exchanged). -/
def encSw : Fin 3 → Fin 2 → ZMod 2 := ![![1, 0], ![0, 1], ![1, 1]]

theorem goodEnc_enc : GoodEnc enc :=
  ⟨by unfold enc; decide, by unfold enc; decide, by unfold enc; decide, by unfold enc; decide⟩

theorem goodEnc_encSw : GoodEnc encSw :=
  ⟨by unfold encSw; decide, by unfold encSw; decide, by unfold encSw; decide,
    by unfold encSw; decide⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ambient binary space `G = 𝔽₂^{ι × Fin 2} ≅ (𝔽₂²)^ι`. -/
abbrev G (ι : Type*) := ι × Fin 2 → ZMod 2

/-- The binary embedding of a word. -/
def emb (E : Fin 3 → Fin 2 → ZMod 2) (x : ι → Fin 3) : G ι := fun p => E (x p.1) p.2

lemma emb_apply (E : Fin 3 → Fin 2 → ZMod 2) (x : ι → Fin 3) (i : ι) (j : Fin 2) :
    emb E x (i, j) = E (x i) j := rfl

lemma emb_injective {E : Fin 3 → Fin 2 → ZMod 2} (hE : GoodEnc E) :
    Function.Injective (emb E : (ι → Fin 3) → G ι) := by
  intro x y h
  funext i
  apply hE.inj
  funext j
  exact congrFun h (i, j)

/-- The local pairing of two letters is `0` if they agree and `1` otherwise. -/
lemma local_pairing (a b : Fin 3) :
    (∑ j : Fin 2, enc b j * encSw a j) = if a = b then 0 else 1 := by
  revert a b; unfold enc encSw; decide

/-- **(2.3)** `[x, y] = d(x,y) mod 2`, where the alternating form is realized as a dot
product. -/
theorem emb_dot (x y : ι → Fin 3) :
    emb enc y ⬝ᵥ emb encSw x = (hammingDist x y : ZMod 2) := by
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  simp only [emb_apply, local_pairing]
  have : ∀ i, (if x i = y i then (0 : ZMod 2) else 1) = if x i ≠ y i then 1 else 0 := by
    intro i; split_ifs <;> simp_all
  simp only [this]
  rw [Finset.sum_boole]
  rfl

/-- The sign character of `𝔽₂`. -/
def chi (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

lemma chi_natCast (d : ℕ) : chi (d : ZMod 2) = (-1 : ℝ) ^ d := by
  rcases Nat.even_or_odd d with h | h
  · rw [h.neg_one_pow, chi, if_pos ((ZMod.natCast_eq_zero_iff_even).2 h)]
  · rw [h.neg_one_pow, chi, if_neg ((ZMod.natCast_ne_zero_iff_odd).2 h)]

lemma abs_chi (z : ZMod 2) : |chi z| = 1 := by
  unfold chi; split_ifs <;> simp

/-- The pairing in terms of Hamming distance. -/
theorem chi_emb_dot (x y : ι → Fin 3) :
    chi (emb enc y ⬝ᵥ emb encSw x) = (-1 : ℝ) ^ hammingDist x y := by
  rw [emb_dot, chi_natCast]

/-- **Sidon property (Section 2.2).** In a trifferent code, every nonzero sum of two
codewords determines the unordered pair. -/
theorem sidon {E : Fin 3 → Fin 2 → ZMod 2} (hE : GoodEnc E) {C : Finset (ι → Fin 3)}
    (hC : IsTrifferent C) {x y x' y' : ι → Fin 3} (hx : x ∈ C) (hy : y ∈ C) (hx' : x' ∈ C)
    (hy' : y' ∈ C) (hxy : x ≠ y) (h : emb E x + emb E y = emb E x' + emb E y') :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  by_contra hne
  push_neg at hne
  have inj := emb_injective (ι := ι) hE
  have c1 : ∀ a b c d : ZMod 2, a + b = c + d → d = a + b + c := by decide
  have c2 : ∀ a b c : ZMod 2, a + b = c + c → a = b := by decide
  have h1 : x ≠ x' := by
    rintro rfl
    exact hne.1 rfl (inj (add_left_cancel h))
  have h2 : x ≠ y' := by
    rintro rfl
    have : emb E y = emb E x' := by
      have h' : emb E x + emb E y = emb E x + emb E x' := by rw [h, add_comm]
      exact add_left_cancel h'
    exact hne.2 rfl (inj this)
  have h3 : y ≠ x' := by
    rintro rfl
    have : emb E x = emb E y' := by
      have h' : emb E x + emb E y = emb E y' + emb E y := by rw [h, add_comm]
      exact add_right_cancel h'
    exact hne.2 (inj this) rfl
  have hx'y' : x' ≠ y' := by
    rintro rfl
    apply hxy
    apply inj
    funext p
    exact c2 _ _ _ (congrFun h p)
  obtain ⟨i, hi1, hi2, hi3⟩ := hC x hx y hy x' hx' hxy h1 h3
  apply hE.ne_zero (y' i)
  funext j
  have key := c1 _ _ _ _ (congrFun h (i, j))
  simp only [Pi.add_apply, emb_apply] at key
  rw [key]
  have := congrFun (hE.sum_three _ _ _ hi1 hi2 hi3) j
  simpa using this

end Trifferent
