import RequestProject.Verified.StageFractionField
import RequestProject.Verified.QuadraticFromOrderTwo
import Mathlib

/-!
# The adjacent generic-fibre dichotomy (new-prompt §7)

Consuming the order-two field theorem (`adjacentQuotient_card_eq_two`) and the
adjacent fixed-field theorem (`adjacent_fraction_isInvariant`), the generic fibre
of every adjacent stage extension is either trivial (the fraction-field map is
surjective) or a genuine quadratic extension carrying
`QuadraticGenericFiberData`.

Main declarations:

* group-order-two helpers `card_two_sq_eq_one`, `card_two_exists_ne_one`,
  `card_two_eq_one_or`;
* `TwoGroupTower.adjacent_generic_trivial_or_quadratic` (new-prompt §7).
-/

namespace VasiuICM.Verified

section CardTwo

variable {Q : Type*} [Group Q] [Finite Q]

/-- In a group of order `2`, every element squares to the identity. -/
theorem card_two_sq_eq_one (h : Nat.card Q = 2) (q : Q) : q ^ 2 = 1 := by
  haveI : Fintype Q := Fintype.ofFinite Q
  have hc : Fintype.card Q = 2 := by rw [← Nat.card_eq_fintype_card]; exact h
  rw [← hc]; exact pow_card_eq_one

/-- A group of order `2` has a non-identity element. -/
theorem card_two_exists_ne_one (h : Nat.card Q = 2) : ∃ q₀ : Q, q₀ ≠ 1 := by
  haveI : Nontrivial Q := by
    haveI : Fintype Q := Fintype.ofFinite Q
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]; omega
  exact exists_ne 1

/-- In a group of order `2` with distinguished non-identity `q₀`, every element is
either `1` or `q₀`. -/
theorem card_two_eq_one_or (h : Nat.card Q = 2) {q₀ : Q} (hq₀ : q₀ ≠ 1) (q : Q) :
    q = 1 ∨ q = q₀ := by
  classical
  by_contra hcon
  push_neg at hcon
  haveI : Fintype Q := Fintype.ofFinite Q
  have h3 : ({1, q₀, q} : Finset Q).card ≤ Fintype.card Q := Finset.card_le_univ _
  have hcard3 : ({1, q₀, q} : Finset Q).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hcon.2.symm]
    · simp [hq₀.symm, Ne.symm hcon.1]
  rw [hcard3, ← Nat.card_eq_fintype_card, h] at h3
  omega

end CardTwo

namespace TwoGroupTower

variable {B G : Type*} [CommRing B] [Group G] [Finite G] [MulSemiringAction G B] [IsDomain B]

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 2000000 in
/-- **The adjacent generic-fibre dichotomy** (new-prompt §7).

For each adjacent stage extension `A_i ⊆ A_{i+1}`, with `2 ≠ 0` in `Frac(A_i)`,
either:

1. the induced fraction-field map `Frac(A_i) → Frac(A_{i+1})` is surjective (the
   generic fibre is trivial); or
2. there is genuine `QuadraticGenericFiberData` on the actual adjacent extension
   (the generic fibre is `Frac(A_{i+1}) = Frac(A_i)(√z)`).

The order-two quotient `Q_i` (of order `2` by `adjacentQuotient_card_eq_two`) has
a unique non-identity coset `q₀`; its fraction-field automorphism
`σ = adjacentFractionAction q₀` is an involution whose fixed field is exactly
`Frac(A_i)` (by `adjacent_fraction_isInvariant`).  The dichotomy is then the
trivial/quadratic split of `QuadraticGenericFiberData.ofOrderTwoAut`. -/
theorem adjacent_generic_trivial_or_quadratic (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal]
    (h2 : letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
      (2 : FractionRing (StageRing T i)) ≠ 0) :
    letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
    letI : FaithfulSMul (StageRing T i) (StageRing T (i+1)) := adjacent_faithfulSMul T hi
    Function.Surjective
        (algebraMap (FractionRing (StageRing T i)) (FractionRing (StageRing T (i+1))))
      ∨ Nonempty (QuadraticGenericFiberData (R := StageRing T i) (E := StageRing T (i+1))) := by
  letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
  haveI : FaithfulSMul (StageRing T i) (StageRing T (i+1)) := adjacent_faithfulSMul T hi
  haveI : Algebra (StageRing T i) (FractionRing (StageRing T (i+1))) := inferInstance
  haveI : FaithfulSMul (StageRing T i) (FractionRing (StageRing T (i+1))) := inferInstance
  letI : MulSemiringAction (AdjacentQuotient T i hi) (StageRing T (i+1)) :=
    MulSemiringAction.compHom _ (adjacentQuotientAction T hi)
  letI : SMulCommClass (AdjacentQuotient T i hi) (StageRing T i) (StageRing T (i+1)) :=
    adjacentQuotient_smulCommClass T hi
  letI := fracMulSemiringAction (StageRing T i) (StageRing T (i+1)) (AdjacentQuotient T i hi)
  haveI hInv :
      Algebra.IsInvariant (FractionRing (StageRing T i)) (FractionRing (StageRing T (i+1)))
        (AdjacentQuotient T i hi) := adjacent_fraction_isInvariant T hi
  have hcard : Nat.card (AdjacentQuotient T i hi) = 2 := adjacentQuotient_card_eq_two T hi
  obtain ⟨q₀, hq₀⟩ := card_two_exists_ne_one hcard
  set σ := adjacentFractionAction T hi q₀ with hσ
  -- `σ` is an involution.
  have hinv : ∀ y, σ (σ y) = y := by
    intro y
    have hsq : q₀ ^ 2 = 1 := card_two_sq_eq_one hcard q₀
    have : (adjacentFractionAction T hi (q₀ * q₀)) y = y := by
      rw [← sq, hsq, map_one]; rfl
    rwa [map_mul] at this
  -- `σ`-fixed elements lie in `Frac(A_i)`.
  have hfix : ∀ y, σ y = y →
      y ∈ (algebraMap (FractionRing (StageRing T i)) (FractionRing (StageRing T (i+1)))).range := by
    intro y hyfix
    apply Algebra.IsInvariant.isInvariant (G := AdjacentQuotient T i hi) y
    intro q
    rcases card_two_eq_one_or hcard hq₀ q with hq1 | hqq0
    · subst hq1; exact one_smul _ _
    · subst hqq0; exact hyfix
  by_cases hne : ∃ x, σ x ≠ x
  · exact Or.inr ⟨QuadraticGenericFiberData.ofOrderTwoAut σ hinv hne hfix h2⟩
  · push_neg at hne
    refine Or.inl (fun y => ?_)
    obtain ⟨t, ht⟩ := hfix y (hne y)
    exact ⟨t, ht⟩

end TwoGroupTower

end VasiuICM.Verified
