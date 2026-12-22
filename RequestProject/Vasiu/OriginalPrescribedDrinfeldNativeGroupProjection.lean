import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeProjection
import RequestProject.Vasiu.OriginalPointedGroupObjectIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exact native group isomorphism and its named projection; subsequent
section arithmetic need not unfold the pointed isomorphism. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

def originalStageNativeGroupIso :
    Grp.mk (originalStageAbelianScheme R D).toCommGroupSchemeOver.overObj ≅
      Grp.mk (projectiveCommGroupScheme (originalStageNativeCurve R D)).overObj := by
  letI : IsProper (structureMorphism (originalStageNativeCurve R D)) := structureMorphism_isProper _
  letI : IsSeparated (projectiveCommGroupScheme (originalStageNativeCurve R D)).hom :=
    inferInstanceAs (IsSeparated (structureMorphism (originalStageNativeCurve R D)))
  exact (originalStageAbelianScheme R D).pointedGroupObjectIso
    (projectiveCommGroupScheme (originalStageNativeCurve R D))
    (originalStageNativeIso R D) (originalStageNativeIso_over R D)
    (originalStageNativeIso_origin R D)

theorem originalStageNativeGroupIso_inv_projection :
    (originalStageNativeGroupIso R D).inv.hom.hom.left ≫
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) =
      originalStageNativeProjection R D := by
  rw [originalStageNativeProjection_eq]
  rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeGroupIso
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeGroupIso_inv_projection
