import RequestProject.Vasiu.AwayIntegralLevelOriginalStageMaps
import RequestProject.Vasiu.OriginalPrescribedStageMatrixIdentity
import RequestProject.Vasiu.OriginalPrescribedStageMatrixMultiplication

/-! Actual inverse-residue stage laws. Scheme composition is opposite to
represented group multiplication, exactly as native Aut multiplication requires. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

theorem awayIntegralLevelOriginalStageMap_one
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    awayIntegralLevelOriginalStageMap p hp hp5 1 i = 𝟙 _ := by
  rw [awayIntegralLevelOriginalStageMap, inv_one, awayIntegralLevelOriginalIndexResidue_one]
  exact originalStageMatrixMap_one ((basePrime p hp).localRing)
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property) i.property

theorem awayIntegralLevelOriginalStageMap_mul
    (g h : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    awayIntegralLevelOriginalStageMap p hp hp5 (g*h) i =
      awayIntegralLevelOriginalStageMap p hp hp5 h i ≫ awayIntegralLevelOriginalStageMap p hp hp5 g i := by
  unfold awayIntegralLevelOriginalStageMap
  rw [awayIntegralLevelOriginalIndexResidue_inverse_mul]
  exact (originalStageMatrixMap_mul ((basePrime p hp).localRing)
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property) i.property
    (awayIntegralLevelOriginalIndexResidue p hp hp5 i h⁻¹)
    (awayIntegralLevelOriginalIndexResidue p hp hp5 i g⁻¹)).symm

end VasiuICM
#print axioms VasiuICM.awayIntegralLevelOriginalStageMap_one
#print axioms VasiuICM.awayIntegralLevelOriginalStageMap_mul
