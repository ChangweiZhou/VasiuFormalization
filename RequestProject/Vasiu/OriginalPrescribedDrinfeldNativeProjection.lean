import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeStageMapEquations
import RequestProject.Vasiu.NativeCubicBaseChangeCoefficientProjection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Named SAME-stage projection and its opaque defining equation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

def originalStageNativeProjection :
    projectiveScheme (originalStageNativeCurve R D) ⟶ (universalAbelianScheme R).carrier :=
  projectiveCoefficientMap (universalCurve R) (algebraMap (CoordinateRing R) D.carrier)

theorem originalStageNativeProjection_eq :
    originalStageNativeProjection R D =
      (originalStageNativeIso R D).inv ≫
        pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) :=
  (nativeCubicBaseChange_inv_projection (universalCurve R)
    (algebraMap (CoordinateRing R) D.carrier)).symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeProjection_eq
