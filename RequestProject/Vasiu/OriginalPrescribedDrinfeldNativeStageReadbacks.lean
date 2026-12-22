import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeSectionProjection
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeProjectionMultiplication

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal section and multiplication readbacks to the original SAME
universal family at the finite prescribed stage. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

theorem originalStageNativeSection_nsmul_projection
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) (k : ℕ) :
    ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) k (originalStageNativeSection R D P)).val ≫
        originalStageNativeProjection R D =
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        D.baseMap k P).val := by
  rw [CommGroupSchemeOver.native_nsmul_val,CommGroupSchemeOver.native_nsmul_val,
    Category.assoc,originalStageNativeProjection_mulByN,← Category.assoc,
    originalStageNativeSection_projection]

theorem originalStageNativeFirst_lower_projection :
    ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (i.val/3) (originalStageNativeFirst R D)).val ≫
        originalStageNativeProjection R D = D.baseMap ≫ (universalIntrinsicFirst R).val :=
  (originalStageNativeSection_nsmul_projection R D D.first (i.val/3)).trans D.first_lower

theorem originalStageNativeSecond_lower_projection :
    ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (i.val/3) (originalStageNativeSecond R D)).val ≫
        originalStageNativeProjection R D = D.baseMap ≫ (universalIntrinsicSecond R).val :=
  (originalStageNativeSection_nsmul_projection R D D.second (i.val/3)).trans D.second_lower

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeSection_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeSection_nsmul_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeFirst_lower_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeSecond_lower_projection
