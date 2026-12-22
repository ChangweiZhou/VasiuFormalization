import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeProjection
import RequestProject.Vasiu.CartesianSectionProjectionEquationTokens
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeIsoProjection
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeGraphProjection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! One exact-term section/projection equation, separately checked from powers. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

theorem originalStageNativeSection_projection
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    (originalStageNativeSection R D P).val ≫ originalStageNativeProjection R D = P.val := by
  exact section_projection_of_forward_equations
    (originalStageNativeSection R D P).val
    (graphOver (g := originalStageCoefficientMap R D) (universalAbelianScheme R).hom
      (originalStageSectionRebase R D P).val (originalStageSectionRebase R D P).property)
    (originalStageNativeIso R D).hom
    (pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D))
    (originalStageNativeProjection R D) P.val P.val
    (originalStageNativeSection_val R D P) (originalStageNativeIso_projection R D)
    (originalStageNativeGraph_projection R D P) (Eq.refl P.val)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeSection_projection
