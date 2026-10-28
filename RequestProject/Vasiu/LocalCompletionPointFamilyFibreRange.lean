import RequestProject.Vasiu.LocalCompletionPointClosedFibreRange
import RequestProject.Vasiu.LocalCompletionPointFamilyPowerZeroPullback

/-! The actual ORIGINAL zeroth-thickening map to the localized completion
family is a closed immersion and has exactly the native closed-fibre range. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable (B : Type u) [CommRing B] [IsLocalRing B]
variable {X : Scheme.{u}} (p : X ⟶ Spec (.of B))

instance localCompletionPointFamilyPowerZeroRestriction_isClosedImmersion :
    IsClosedImmersion (localCompletionPointFamilyPowerZeroRestriction B p) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (localCompletionPointFamilyPowerZeroRestriction_isPullback B p).flip inferInstance

theorem localCompletionPointFamilyPowerZeroRestriction_fibre_range :
    let q := pullback.snd p (localCompletionPointSpecMap B ≫
      coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B))
    Set.range (localCompletionPointFamilyPowerZeroRestriction B p) =
      Set.range (q.fiberι (IsLocalRing.closedPoint (LocalCompletionPointRing B))) := by
  dsimp only
  let q := pullback.snd p (localCompletionPointSpecMap B ≫
    coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B))
  let H := localCompletionPointFamilyPowerZeroRestriction_isPullback B p
  have hr : Set.range (localCompletionPointFamilyPowerZeroRestriction B p) =
      Set.range (pullback.fst q (localCompletionPointPowerZeroSpecMap B)) :=
    range_eq_range_of_surjective
      (localCompletionPointFamilyPowerZeroRestriction B p)
      (pullback.fst q (localCompletionPointPowerZeroSpecMap B))
      H.isoPullback.hom H.isoPullback_hom_fst
  exact hr.trans (localCompletionPointPowerZero_fibre_range B q)

end VasiuICM
#print axioms VasiuICM.localCompletionPointFamilyPowerZeroRestriction_isClosedImmersion
#print axioms VasiuICM.localCompletionPointFamilyPowerZeroRestriction_fibre_range
