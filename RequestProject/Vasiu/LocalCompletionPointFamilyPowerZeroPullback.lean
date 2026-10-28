import RequestProject.Vasiu.LocalCompletionPointFamilyRestriction

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable (B : Type u) [CommRing B] [IsLocalRing B]
variable {X : Scheme.{u}} (p : X ⟶ Spec (.of B))

theorem localCompletionPointFamilyPowerZeroRestriction_isPullback :
    IsPullback (localCompletionPointFamilyPowerZeroRestriction B p)
      (pullback.snd p (idealPowerCoefficientStructure (IsLocalRing.maximalIdeal B) 0))
      (pullback.snd p (localCompletionPointSpecMap B ≫
        coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B)))
      (localCompletionPointPowerZeroSpecMap B) := by
  have H : IsPullback
      (localCompletionPointFamilyPowerZeroRestriction B p ≫ pullback.fst p
        (localCompletionPointSpecMap B ≫
          coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B)))
      (pullback.snd p (idealPowerCoefficientStructure (IsLocalRing.maximalIdeal B) 0))
      p (localCompletionPointPowerZeroSpecMap B ≫
        (localCompletionPointSpecMap B ≫
          coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B))) := by
    rw [localCompletionPointFamilyPowerZeroRestriction_fst,
      ← Category.assoc, localCompletionPointPowerZeroSpecMap_completion,
      coefficientCompletedPowerBaseRestriction_structure]
    exact IsPullback.of_hasPullback p
      (idealPowerCoefficientStructure (IsLocalRing.maximalIdeal B) 0)
  exact H.of_right (localCompletionPointFamilyPowerZeroRestriction_snd B p)
    (IsPullback.of_hasPullback p (localCompletionPointSpecMap B ≫
      coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B)))

end VasiuICM
#print axioms VasiuICM.localCompletionPointFamilyPowerZeroRestriction_isPullback
