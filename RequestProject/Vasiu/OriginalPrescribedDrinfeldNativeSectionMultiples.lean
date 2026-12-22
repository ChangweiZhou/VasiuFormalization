import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeTransitionMarkings

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Native marking transport respects actual section multiplication, with
literal projection readbacks rather than reduction of subtype proofs. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

theorem originalStageNativeSection_nsmul
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) (k : ℕ) :
    originalStageNativeSection R D
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul D.baseMap k P) =
    (projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) k (originalStageNativeSection R D P) := by
  apply originalStageNativeSection_ext R D
  rw [originalStageNativeSection_projection,originalStageNativeSection_nsmul_projection]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeSection_nsmul
