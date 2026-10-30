import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeIsoProjection
import RequestProject.Vasiu.EpiProjectionIntertwining

/-! Multiplication compatibility of the literal original coefficient map,
using exact named forward equations and no rebased subtype reduction. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

theorem originalStageNativeProjection_mulByN (k : ℕ) :
    (projectiveCommGroupScheme (originalStageNativeCurve R D)).mulByN k ≫
      originalStageNativeProjection R D =
    originalStageNativeProjection R D ≫ (universalAbelianScheme R).toCommGroupSchemeOver.mulByN k :=
  projection_intertwine_of_epi (originalStageNativeIso R D).hom
    ((originalStageAbelianScheme R D).toCommGroupSchemeOver.mulByN k)
    ((projectiveCommGroupScheme (originalStageNativeCurve R D)).mulByN k)
    ((universalAbelianScheme R).toCommGroupSchemeOver.mulByN k)
    (pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D))
    (originalStageNativeProjection R D)
    (originalStageNativeIso_projection R D) (originalStageNativeIso_mulByN R D k)
    ((universalAbelianScheme R).toCommGroupSchemeOver.mulByN_baseChange
      (originalStageCoefficientMap R D) k)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeProjection_mulByN
