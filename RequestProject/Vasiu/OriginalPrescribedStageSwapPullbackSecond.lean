import RequestProject.Vasiu.OriginalPrescribedStageSwapPullbackIso
import RequestProject.Vasiu.DirectIteratedAbelianBaseChangeSection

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
local instance originalSwapPullbackSecondGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

theorem originalStageSwapPullbackIso_second :
    (originalStageMarkedFamily R D).first.val ≫ (originalStageSwapPullbackIso R D).hom =
      ((originalStageMarkedFamily R D).baseChange (originalStageSwapAlgebra R D).toRingHom).second.val := by
  rw [originalStageSwapPullbackIso,Iso.trans_hom,← Category.assoc]
  change ((originalStageMarkedFamily R D).swap.second.val ≫
    (OriginalMarkedFamily.classifierPullbackIso R (originalStageMarkedFamily R D).swap).hom) ≫ _ = _
  rw [(OriginalMarkedFamily.classifierPullbackIso_spec R (originalStageMarkedFamily R D).swap).2.2.2]
  exact AbelianSchemeCore.directIteratedBaseChangeIso_liftSection (universalAbelianScheme R)
    (originalStageCoefficientMap R D)
    (Spec.map (CommRingCat.ofHom (originalStageSwapAlgebra R D).toRingHom))
    (Spec.map (CommRingCat.ofHom (OriginalMarkedFamily.classifierAlgHom R
      (originalStageMarkedFamily R D).swap).toRingHom))
    (originalStageSwap_classifier_square R D) (universalIntrinsicSecond R)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSwapPullbackIso_second
