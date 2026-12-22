import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeStage
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal coefficient compatibility of the two original finite-stage
native curves. This is an equality, not a newly chosen Weierstrass model. -/
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

theorem originalStageNativeCurve_transition :
    (originalStageNativeCurve R D).map
      (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom =
      originalStageNativeCurve R E := by
  dsimp only [originalStageNativeCurve]
  rw [WeierstrassCurve.map_map]
  congr 1
  ext x
  exact (originalPrescribedDrinfeldTransition R hij hthree D E).commutes x

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeCurve_transition
