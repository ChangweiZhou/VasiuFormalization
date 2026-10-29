import RequestProject.Vasiu.IntegralThreeTorsionSchemeSections
import RequestProject.Vasiu.StandardModularLevelThreeUniversalMarkedFamily
import RequestProject.Vasiu.StandardModularLevelThreeMarkedProjectiveChange

/-! The exact prescribed universal P and Q, not merely some two split points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
open WeierstrassCubic
variable (R : Type) [CommRing R]

theorem coordinateSection_first : coordinateSection R 0 false =
    (universalMarkedPresentation R).firstSection := by
  apply congrArg (affineAlgSection (universalCurve R))
  apply affineCoordinateAlgHom_ext
  · rw [coordinateAlgHom_X]
    exact (affineEquationAlgHom_X (universalMarkedPresentation R).curve
      (universalMarkedPresentation R).isLevel.equation_P).symm
  · rw [coordinateAlgHom_Y]
    exact (affineEquationAlgHom_Y (universalMarkedPresentation R).curve
      (universalMarkedPresentation R).isLevel.equation_P).symm

theorem coordinateSection_second : coordinateSection R 1 false =
    (universalMarkedPresentation R).secondSection := by
  apply congrArg (affineAlgSection (universalCurve R))
  apply affineCoordinateAlgHom_ext
  · rw [coordinateAlgHom_X]
    exact (affineEquationAlgHom_X (universalMarkedPresentation R).curve
      (universalMarkedPresentation R).isLevel.equation_Q).symm
  · rw [coordinateAlgHom_Y]
    have h : yCoordinates R 1 false = bCoord R + cCoord R := by
      change cCoord R + cCoord R * tParameter R = bCoord R + cCoord R
      rw [c_mul_tParam,add_comm]
    exact h.trans (affineEquationAlgHom_Y (universalMarkedPresentation R).curve
      (universalMarkedPresentation R).isLevel.equation_Q).symm

end VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.coordinateSection_first
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionSections.coordinateSection_second
