import RequestProject.Conditional.StandardSl2RepresentationBound

/-!
# Easy-range standard-subtorus recovery in AE.3

This file constructs the existing `PLieRecoverableTorusData` from actual
standard-subtorus character data and the numerical bound `p > 2s`.  Modular
nondivisibility is derived, not stored.
-/

namespace VasiuICM

open scoped TensorProduct

universe uR uK uM uJ uX uW uB uT

variable {R : Type uR} [CommRing R] [IsLocalRing R]
variable {K : Type uK} [Field K] [Algebra R K]
variable {M : Type uM} [AddCommGroup M] [Module R M]

/-- **Actual standard-coroot subtorus representation data in the easy range of
AE.3.**  It contains the character restrictions, common generic basis, and
actual Lie operators.  The standard `SL₂` classification supplies only the
weight-difference size bound; `p`-Lie recoverability is not a field. -/
structure EasyRangeStandardSubtorusData (p s : ℕ)
    (R : Type uR) (K : Type uK) (M : Type uM)
    [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] where
  two_mul_s_lt_p : 2 * s < p
  Generator : Type uJ
  generatorFintype : Fintype Generator
  generatorDecidableEq : DecidableEq Generator
  Character : Type uX
  characterFintype : Fintype Character
  characterDecidableEq : DecidableEq Character
  WeightIndex : Generator → Type uW
  weightIndexFintype : ∀ j, Fintype (WeightIndex j)
  weightIndexDecidableEq : ∀ j, DecidableEq (WeightIndex j)
  restrictedIndex : Character → ∀ j, WeightIndex j
  restrictions_injective : Function.Injective (fun χ j => restrictedIndex χ j)
  restrictedWeight : ∀ j, WeightIndex j → ℤ
  restrictedWeight_injective : ∀ j, Function.Injective (restrictedWeight j)
  standard_weight_difference_bound : ∀ j a b,
    (restrictedWeight j a - restrictedWeight j b).natAbs ≤ 2 * s
  H : Generator → Module.End R M
  H_commute : Pairwise fun j k => Commute (H j) (H k)
  basisIndex : Type uB
  basisIndexFintype : Fintype basisIndex
  genericBasis : Module.Basis basisIndex K (K ⊗[R] M)
  basisCharacter : basisIndex → Character
  character_occurs : Function.Surjective basisCharacter
  generic_action : ∀ j b,
    LinearMap.baseChange K (H j) (genericBasis b) =
      (restrictedWeight j (restrictedIndex (basisCharacter b) j) : K) • genericBasis b

namespace EasyRangeStandardSubtorusData

/-- **Actual easy-range standard subtori form `p`-Lie-recoverable data.**  The
nondivisibility field is proved from `p>2s` and the standard weight bound. -/
noncomputable def toPLieRecoverableTorusData
    (E : EasyRangeStandardSubtorusData p s R K M) :
    PLieRecoverableTorusData p R K M where
  Generator := E.Generator
  generatorFintype := E.generatorFintype
  generatorDecidableEq := E.generatorDecidableEq
  Character := E.Character
  characterFintype := E.characterFintype
  characterDecidableEq := E.characterDecidableEq
  WeightIndex := E.WeightIndex
  weightIndexFintype := E.weightIndexFintype
  weightIndexDecidableEq := E.weightIndexDecidableEq
  restrictedIndex := E.restrictedIndex
  restrictions_injective := E.restrictions_injective
  restrictedWeight := E.restrictedWeight
  restrictedWeight_injective := E.restrictedWeight_injective
  restrictedWeight_nondivisible := by
    intro j a b hab
    apply standardSubtorus_nondivisible_of_two_mul_s_lt_p E.two_mul_s_lt_p
    · exact fun h => hab (E.restrictedWeight_injective j h)
    · exact E.standard_weight_difference_bound j a b
  H := E.H
  H_commute := E.H_commute
  basisIndex := E.basisIndex
  basisIndexFintype := E.basisIndexFintype
  genericBasis := E.genericBasis
  basisCharacter := E.basisCharacter
  character_occurs := E.character_occurs
  generic_action := E.generic_action

/-- **Easy-range torus recovery in the corrected semisimple case of AE.3.**
Actual standard subtori with the standard weight bound and `p>2s` are
`p`-Lie recoverable, so equality of their actual represented Lie operators
recovers the faithful represented maximal torus, relative only to the existing
faithful split-torus reconstruction endpoint. -/
theorem ae3_torusRecovery_of_two_mul_s_lt_p
    (E : EasyRangeStandardSubtorusData p s R K M)
    [CharP (IsLocalRing.ResidueField R) p]
    (hM : Function.Injective (TensorProduct.mk R K M 1))
    {RepresentedTorus : Type uT}
    (I : PLieRecoverableTorusData.RepresentedSplitTorusLieAction RepresentedTorus
      E.toPLieRecoverableTorusData hM)
    (T₁ T₂ : RepresentedTorus) (hT₁ : I.faithful T₁) (hT₂ : I.faithful T₂)
    (hLie : ∀ j, I.lieAction T₁ j = I.lieAction T₂ j) : T₁ = T₂ := by
  exact E.toPLieRecoverableTorusData.pLieRecoverable_tori_equal_of_lie_equal
    hM I T₁ T₂ hT₁ hT₂ hLie

end EasyRangeStandardSubtorusData
end VasiuICM

#print axioms VasiuICM.EasyRangeStandardSubtorusData.toPLieRecoverableTorusData
#print axioms VasiuICM.EasyRangeStandardSubtorusData.ae3_torusRecovery_of_two_mul_s_lt_p
