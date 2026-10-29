import RequestProject.Vasiu.DeuringThreeGenericLocalizedEvaluations
import RequestProject.Vasiu.DeuringThreeLocalizedOverlapCoordinates

/-! The constructed generic restrictions satisfy the actual target overlap
relations, with no supplied compatibility premise. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic WeierstrassCubicYChart
variable {K : Type u} [Field K] (a b : K)
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) :=
  projectiveScheme_isIntegral (sourceCurve a b)

@[simp] theorem genericLocalizedAffineEvaluation_map
    (r : AffineCoordinateRing (sourceCurve a b)) :
    genericLocalizedAffineEvaluation a b (sourceLocalizationMap a b r) =
      nativeGenericAffineEvaluation (sourceCurve a b) r :=
  congrArg (fun f => f r) (genericLocalizedAffineEvaluation_restrict a b)

@[simp] theorem genericLocalizedOriginEvaluation_map
    (r : YAffineRing (sourceCurve a b)) :
    genericLocalizedOriginEvaluation a b (originLocalizationMap a b r) =
      nativeGenericYEvaluation (sourceCurve a b) r :=
  congrArg (fun f => f r) (genericLocalizedOriginEvaluation_restrict a b)

theorem genericLocalized_source_coordinates :
    genericLocalizedAffineEvaluation a b (localizedX a b) *
        genericLocalizedOriginEvaluation a b (originLocalizedV a b) =
      genericLocalizedOriginEvaluation a b (originLocalizedU a b) ∧
    genericLocalizedAffineEvaluation a b (localizedY a b) *
        genericLocalizedOriginEvaluation a b (originLocalizedV a b) = 1 := by
  simpa only [localizedX, localizedY, originLocalizedU, originLocalizedV,
    genericLocalizedAffineEvaluation_map, genericLocalizedOriginEvaluation_map] using
    nativeGenericChart_coordinates (sourceCurve a b)

theorem genericLocalized_target_coordinates :
    genericLocalizedAffineEvaluation a b (outputX a b) *
        genericLocalizedOriginEvaluation a b (originOutputV a b) =
      genericLocalizedOriginEvaluation a b (originOutputU a b) ∧
    genericLocalizedAffineEvaluation a b (outputY a b) *
        genericLocalizedOriginEvaluation a b (originOutputV a b) = 1 :=
  localizedOverlap_output_coordinates a b
    (genericLocalizedAffineEvaluation a b) (genericLocalizedOriginEvaluation a b)
    (genericLocalizedEvaluations_base a b)
    (genericLocalized_source_coordinates a b).1 (genericLocalized_source_coordinates a b).2

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.genericLocalized_source_coordinates
#print axioms VasiuICM.DeuringThreeCandidate.genericLocalized_target_coordinates
