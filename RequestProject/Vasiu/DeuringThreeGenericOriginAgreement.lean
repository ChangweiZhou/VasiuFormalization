import RequestProject.Vasiu.DeuringThreeGenericOverlapCoordinates
import RequestProject.Vasiu.DeuringThreeGenericEvaluationSpecReadback
import RequestProject.Vasiu.NativeCubicAffineYChartComparison

/-! The actual generic restriction of the constructed rational Deuring map
agrees with its independently constructed regular origin-neighborhood map. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic WeierstrassCubicYChart RationalExtension
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) :=
  projectiveScheme_isIntegral (sourceCurve a b)
local instance : Nontrivial (LocalizedOrigin a b) := (originEvaluation a b).domain_nontrivial
local instance : Nonempty (originNeighborhood a b) := by
  unfold originNeighborhood
  infer_instance
local instance : IsOpenImmersion (originNeighborhoodInclusion a b) := by
  unfold originNeighborhoodInclusion originLocalizationMap
  infer_instance

theorem genericOriginAgreement :
    nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
        (canonicalLocalizedAffineMap a b) =
      genericPointLiftToNonemptyOpen (originNeighborhoodInclusion a b) ≫
        originNeighborhoodMap a b := by
  have hc :
      Spec.map (CommRingCat.ofHom ((genericLocalizedAffineEvaluation a b).comp
        (localizedAffineRingHom a b))) ≫ affineChartInclusion (targetCurve a b) =
      Spec.map (CommRingCat.ofHom ((genericLocalizedOriginEvaluation a b).comp
        (localizedOriginMap a b).toRingHom)) ≫ inputYChartInclusion (targetCurve a b) := by
    apply affineYChart_compare (targetCurve a b)
    · intro r
      change genericLocalizedAffineEvaluation a b
          (localizedAffineRingHom a b (algebraMap K (AffineCoordinateRing (targetCurve a b)) r)) =
        genericLocalizedOriginEvaluation a b
          (localizedOriginMap a b ((algebraMap K (YAffineRing (targetCurve a b)) : K →+* YAffineRing (targetCurve a b)) r))
      rw [localizedAffineRingHom_base, (localizedOriginMap a b).commutes]
      exact genericLocalizedEvaluations_base a b r
    · change genericLocalizedAffineEvaluation a b (localizedAffineRingHom a b
          (affineX (targetCurve a b))) *
          genericLocalizedOriginEvaluation a b (localizedOriginMap a b
            (affineV (targetCurve a b))) =
        genericLocalizedOriginEvaluation a b (localizedOriginMap a b
          (affineU (targetCurve a b)))
      rw [localizedAffineRingHom_X, localizedOriginMap_V, localizedOriginMap_U]
      exact (genericLocalized_target_coordinates a b).1
    · change genericLocalizedAffineEvaluation a b (localizedAffineRingHom a b
          (affineY (targetCurve a b))) *
          genericLocalizedOriginEvaluation a b (localizedOriginMap a b
            (affineV (targetCurve a b))) = 1
      rw [localizedAffineRingHom_Y, localizedOriginMap_V]
      exact (genericLocalized_target_coordinates a b).2
  simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    genericLocalizedAffineEvaluation_spec, genericLocalizedOriginEvaluation_spec] at hc
  exact hc

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.genericOriginAgreement
