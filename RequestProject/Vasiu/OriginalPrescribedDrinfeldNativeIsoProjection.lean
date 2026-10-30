import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeProjection

/-! Isolated exact actual forward coefficient-isomorphism projection. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

theorem originalStageNativeIso_projection :
    (originalStageNativeIso R D).hom ≫ originalStageNativeProjection R D =
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) :=
  nativeCubicBaseChange_hom_coefficientMap (universalCurve R)
    (algebraMap (CoordinateRing R) D.carrier)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeIso_projection
