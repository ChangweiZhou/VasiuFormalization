import RequestProject.Vasiu.OriginalCoefficientStageGroundAlgebra
import RequestProject.Vasiu.StandardModularLevelThreeNormalBaseChange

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
