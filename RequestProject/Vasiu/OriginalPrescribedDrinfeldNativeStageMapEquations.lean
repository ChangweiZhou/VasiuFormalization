import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeStage
import RequestProject.Vasiu.ThreePowerSectionTransitionArithmetic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Opaque SAME-term equations: these prevent downstream arithmetic from
reducing the concrete coefficient isomorphism or the native group structure. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

theorem originalStageNativeSection_val
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    (originalStageNativeSection R D P).val =
      graphOver (universalAbelianScheme R).hom
        (originalStageSectionRebase R D P).val (originalStageSectionRebase R D P).property ≫
          (originalStageNativeIso R D).hom := rfl

theorem originalStageNativeIso_mulByN (k : ℕ) :
    (originalStageAbelianScheme R D).toCommGroupSchemeOver.mulByN k ≫
      (originalStageNativeIso R D).hom =
    (originalStageNativeIso R D).hom ≫
      (projectiveCommGroupScheme (originalStageNativeCurve R D)).mulByN k := by
  letI : IsProper (structureMorphism (originalStageNativeCurve R D)) :=
    structureMorphism_isProper _
  letI : IsSeparated (projectiveCommGroupScheme (originalStageNativeCurve R D)).hom :=
    inferInstanceAs (IsSeparated (structureMorphism (originalStageNativeCurve R D)))
  exact (originalStageAbelianScheme R D).pointedMorphism_mulByN
    (projectiveCommGroupScheme (originalStageNativeCurve R D))
    (originalStageNativeIso R D).hom (originalStageNativeIso_over R D)
    (originalStageNativeIso_origin R D) k

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeSection_val
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeIso_mulByN
