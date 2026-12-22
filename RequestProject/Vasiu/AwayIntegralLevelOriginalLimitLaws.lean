import RequestProject.Vasiu.AwayIntegralLevelOriginalLimitMap
import RequestProject.Vasiu.AwayIntegralLevelOriginalStageLaws

/-! Identity and composition on the SAME original inverse-limit scheme,
from the produced finite classifier action laws, without a finite-relation premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

theorem awayIntegralLevelOriginalLimitMap_one :
    awayIntegralLevelOriginalLimitMap p hp hp5 1 = 𝟙 _ := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit ((basePrime p hp).localRing)).hom_ext
  intro i
  change awayIntegralLevelOriginalLimitMap p hp hp5 1 ≫
    originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i.unop =
    (𝟙 _) ≫ originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i.unop
  rw [awayIntegralLevelOriginalLimitMap_projection, awayIntegralLevelOriginalLimitLeg,
    awayIntegralLevelOriginalStageMap_one, Category.comp_id, Category.id_comp]

theorem awayIntegralLevelOriginalLimitMap_mul
    (g h : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) :
    awayIntegralLevelOriginalLimitMap p hp hp5 (g*h) =
      awayIntegralLevelOriginalLimitMap p hp hp5 h ≫ awayIntegralLevelOriginalLimitMap p hp hp5 g := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit ((basePrime p hp).localRing)).hom_ext
  intro i
  change awayIntegralLevelOriginalLimitMap p hp hp5 (g*h) ≫
    originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i.unop =
    (awayIntegralLevelOriginalLimitMap p hp hp5 h ≫ awayIntegralLevelOriginalLimitMap p hp hp5 g) ≫
      originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i.unop
  calc
    _ = originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i.unop ≫
        (awayIntegralLevelOriginalStageMap p hp hp5 h i.unop ≫ awayIntegralLevelOriginalStageMap p hp hp5 g i.unop) := by
      rw [awayIntegralLevelOriginalLimitMap_projection, awayIntegralLevelOriginalLimitLeg,
        awayIntegralLevelOriginalStageMap_mul]
    _ = (awayIntegralLevelOriginalLimitMap p hp hp5 h ≫
        originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i.unop) ≫
        awayIntegralLevelOriginalStageMap p hp hp5 g i.unop := by
      rw [awayIntegralLevelOriginalLimitMap_projection, awayIntegralLevelOriginalLimitLeg, Category.assoc]
    _ = _ := by
      simpa only [awayIntegralLevelOriginalLimitLeg, Category.assoc] using!
        congrArg (fun k => awayIntegralLevelOriginalLimitMap p hp hp5 h ≫ k)
          (awayIntegralLevelOriginalLimitMap_projection p hp hp5 g i.unop).symm

end VasiuICM
#print axioms VasiuICM.awayIntegralLevelOriginalLimitMap_one
#print axioms VasiuICM.awayIntegralLevelOriginalLimitMap_mul
