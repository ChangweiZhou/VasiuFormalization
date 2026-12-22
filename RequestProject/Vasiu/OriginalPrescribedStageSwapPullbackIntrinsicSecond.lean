import RequestProject.Vasiu.OriginalPrescribedStageSwapPullbackIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal original marks and higher sections of the actual swap pullback
comparison. Swapping these readbacks a second time recovers the original data. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore WeierstrassCubic
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
local instance originalSwapPullbackIntrinsicSecondGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

theorem originalStageSwapPullbackIso_intrinsicSecond :
    (originalStageIntrinsicFirst R D).val ≫ (originalStageSwapPullbackIso R D).hom =
      ((originalStageMarkedFamily R D).family.localMarkedLiftSection
        (Spec.map (CommRingCat.ofHom (originalStageSwapAlgebra R D).toRingHom))
        (originalStageIntrinsicSecond R D)).val := by
  refine originalStageSwapPullbackIso_section R D
    (originalStageIntrinsicFirst R D) (originalStageIntrinsicSecond R D) ?_
  rw [originalStageIntrinsicSection_projection,originalStageSwapAlgebra_spec]
  exact (OriginalMarkedFamily.classifierProjectedSection_val R
    (originalStageMarkedFamily R D).swap (originalStageIntrinsicFirst R D)).symm.trans
      (originalStageSwapMap_spec R D).2.2.symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSwapPullbackIso_intrinsicSecond
