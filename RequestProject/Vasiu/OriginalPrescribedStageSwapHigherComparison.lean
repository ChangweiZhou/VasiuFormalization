import RequestProject.Vasiu.OriginalPrescribedStageSwapMarkedComparison
import RequestProject.Vasiu.OriginalMarkedSwapHigherReadback

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Opaque higher-section equations through the actual exchanged marked
comparison. These retain the precise original ground transition scalar. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

theorem originalStageSwapTransitionIso_higherFirst :
    ((originalStageMarkedFamily R E).swap.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) (originalStageIntrinsicSecond R E)).val ≫
        (originalStageSwapTransitionIso R hij hthree D E).hom =
      ((originalStageMarkedFamily R D).swap.family.localMarkedLiftSection
        (Spec.map (CommRingCat.ofHom (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom))
        (originalStageIntrinsicSecond R D)).val :=
  OriginalMarkedFamily.swapBaseChangeIso_higher (originalStageMarkedFamily R D)
    (originalStageMarkedFamily R E) (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
    (originalStageFamilyBaseChangeIso R hij hthree D E) (j.val/i.val)
    (originalStageIntrinsicSecond R E) (originalStageIntrinsicSecond R D)
    (originalStageFamilyBaseChangeIso_intrinsicSecond R hij hthree D E)

theorem originalStageSwapTransitionIso_higherSecond :
    ((originalStageMarkedFamily R E).swap.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) (originalStageIntrinsicFirst R E)).val ≫
        (originalStageSwapTransitionIso R hij hthree D E).hom =
      ((originalStageMarkedFamily R D).swap.family.localMarkedLiftSection
        (Spec.map (CommRingCat.ofHom (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom))
        (originalStageIntrinsicFirst R D)).val :=
  OriginalMarkedFamily.swapBaseChangeIso_higher (originalStageMarkedFamily R D)
    (originalStageMarkedFamily R E) (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom
    (originalStageFamilyBaseChangeIso R hij hthree D E) (j.val/i.val)
    (originalStageIntrinsicFirst R E) (originalStageIntrinsicFirst R D)
    (originalStageFamilyBaseChangeIso_intrinsicFirst R hij hthree D E)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSwapTransitionIso_higherFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSwapTransitionIso_higherSecond
