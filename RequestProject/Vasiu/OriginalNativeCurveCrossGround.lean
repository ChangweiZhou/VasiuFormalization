import RequestProject.Vasiu.OriginalCoefficientStageGroundAlgebra
import RequestProject.Vasiu.StandardModularLevelThreeNormalBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal equality of the original native cubic after the actual stage
coefficient hom; neither curve is chosen afresh. -/
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
variable {i : UnitDrinfeldLevel R} {j : UnitDrinfeldLevel S}
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra S j)
  (hn : i.val = j.val)

theorem originalStageNativeCurve_crossGround :
    (originalStageNativeCurve R D).map
      (originalPrescribedCoefficientStageRingHom R S D E hn) =
    originalStageNativeCurve S E := by
  dsimp only [originalStageNativeCurve]
  rw [WeierstrassCurve.map_map,
    originalPrescribedCoefficientStageRingHom_coefficient R S D E hn,
    ← WeierstrassCurve.map_map, map_universalCurve R S]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeCurve_crossGround
