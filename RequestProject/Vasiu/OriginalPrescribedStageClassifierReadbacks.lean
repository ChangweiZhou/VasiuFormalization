import RequestProject.Vasiu.OriginalPrescribedStageSwapPoint
import RequestProject.Vasiu.OriginalPrescribedStageFamilySectionProjections
import RequestProject.Vasiu.OriginalMarkedClassifierCartesianProjection
import RequestProject.Vasiu.SpecOverNativeAlgebraMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The unexchanged original stage classifies back to its literal old
coefficient morphism. The chosen classifier projection is the actual first
pullback projection, by marked Cartesian uniqueness. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore WeierstrassCubic
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
local instance originalPrescribedStageClassifierReadbacksGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

def originalStageGroundCoefficient : CoordinateRing R →ₐ[R] D.carrier where
  toRingHom := algebraMap (CoordinateRing R) D.carrier
  commutes' _ := rfl

theorem originalStageMarkedFamily_classifier :
    Spec.map (CommRingCat.ofHom (OriginalMarkedFamily.classifierAlgHom R
      (originalStageMarkedFamily R D)).toRingHom) = originalStageCoefficientMap R D := by
  rw [OriginalMarkedFamily.classifierAlgHom_spec]
  exact universalMarkedPullback_classifier R (originalStageGroundCoefficient R D)

theorem originalStageMarkedFamily_classifierProjection :
    OriginalMarkedFamily.classifierProjection R (originalStageMarkedFamily R D) =
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) := by
  let M := originalStageMarkedFamily R D
  let a := originalStageCoefficientMap R D
  have hc := OriginalMarkedFamily.classifierProjection_cartesian R M
  have h0 := OriginalMarkedFamily.classifierProjection_origin R M
  have h1 := OriginalMarkedFamily.classifierProjection_first R M
  have h2 := OriginalMarkedFamily.classifierProjection_second R M
  rw [originalStageMarkedFamily_classifier] at hc h0 h1 h2
  apply markedCartesianComparison_unique (universalMarkedPresentation R)
    (originalStageGroundCoefficient R D).toRingHom M.family.hom
    (OriginalMarkedFamily.classifierProjection R M) hc
    (pullback.fst (universalAbelianScheme R).hom a)
    (IsPullback.of_hasPullback (universalAbelianScheme R).hom a)
    M.family.one M.first.val M.second.val M.family.one_hom M.first.property M.second.property
    h0 _ h1 _ h2 _
  · exact (universalAbelianScheme R).baseChange_one_comp_fst a
  · exact (originalStageMarkedFamily_first_projection R D).trans
      (congrArg (fun s => a ≫ s) (universalIntrinsicFirst_val R))
  · exact (originalStageMarkedFamily_second_projection R D).trans
      (congrArg (fun s => a ≫ s) (universalIntrinsicSecond_val R))

theorem originalStageIntrinsicSection_classifierProjection
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    (OriginalMarkedFamily.classifierProjectedSection R (originalStageMarkedFamily R D)
      (originalStageIntrinsicSection R D P)).val = P.val := by
  rw [OriginalMarkedFamily.classifierProjectedSection_val]
  change (originalStageIntrinsicSection R D P).val ≫
    OriginalMarkedFamily.classifierProjection R (originalStageMarkedFamily R D) = _
  rw [originalStageMarkedFamily_classifierProjection,originalStageIntrinsicSection_projection]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMarkedFamily_classifier
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMarkedFamily_classifierProjection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageIntrinsicSection_classifierProjection
