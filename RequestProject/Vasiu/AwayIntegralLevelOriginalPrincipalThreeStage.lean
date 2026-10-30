import RequestProject.Vasiu.AwayIntegralLevelOriginalStageMaps
import RequestProject.Vasiu.AwayIntegralLevelPrincipalThreeRestriction
import RequestProject.Vasiu.OriginalPrescribedStageMatrixKernelRestriction

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

theorem awayIntegralLevelOriginalStageMap_principalThree
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    awayIntegralLevelOriginalStageMap p hp hp5 (awayPrincipalThreeToIntegralLevel p hp g) i =
      originalReductionKernelMap ((basePrime p hp).localRing)
        (i := (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val)
        (j := i.val) i.property (dvd_refl 3)
        (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property)
        (awayPrincipalThreeOriginalIndexResidue p hp hp5 i g⁻¹) := by
  rw [awayIntegralLevelOriginalStageMap,awayIntegralLevelOriginalIndexResidue_principalThree_inverse]
  exact originalStageMatrixMap_kernel ((basePrime p hp).localRing)
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property)
    i.property (awayPrincipalThreeOriginalIndexResidue p hp hp5 i g⁻¹)

end VasiuICM
#print axioms VasiuICM.awayIntegralLevelOriginalStageMap_principalThree
