import RequestProject.Vasiu.AwayIntegralLevelOriginalStageMaps
import RequestProject.Vasiu.AwayIntegralLevelUnsignedSwapPoint
import RequestProject.Vasiu.OriginalPrescribedStageMatrixSwapAgreement

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

theorem awayIntegralLevelOriginalStageMap_unsignedSwap
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    awayIntegralLevelOriginalStageMap p hp hp5 (awayIntegralLevelUnsignedSwap p hp) i =
      originalStageSwapMap ((basePrime p hp).localRing)
        (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property) := by
  rw [awayIntegralLevelOriginalStageMap, awayIntegralLevelUnsignedSwap_inverseIndexResidue]
  exact originalStageMatrixMap_unsignedSwap ((basePrime p hp).localRing)
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property) i.property

end VasiuICM
#print axioms VasiuICM.awayIntegralLevelOriginalStageMap_unsignedSwap
