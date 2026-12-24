import RequestProject.Vasiu.AwayIntegralLevelOriginalLimitAction
import RequestProject.Vasiu.AwayIntegralLevelOriginalPrincipalThreeStage
import RequestProject.Vasiu.AwayPrincipalThreeOriginalLimitActionReadback

/-! Exact extension of the already constructed principal-three action.
Equality is on the SAME underlying scheme map: the new action fixes the
original ground, while the old principal-three action also fixes the old
coordinate base. No invalid equality of differently based Aut groups is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

theorem awayIntegralLevelOriginalLimitMap_principalThree
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    awayIntegralLevelOriginalLimitMap p hp hp5 (awayPrincipalThreeToIntegralLevel p hp g) =
      (awayPrincipalThreeOriginalLimitAction p hp hp5 g).asIso.hom.left := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit ((basePrime p hp).localRing)).hom_ext
  intro i
  change awayIntegralLevelOriginalLimitMap p hp hp5 (awayPrincipalThreeToIntegralLevel p hp g) ≫
    originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i.unop =
    (awayPrincipalThreeOriginalLimitAction p hp hp5 g).asIso.hom.left ≫
      originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i.unop
  rw [awayIntegralLevelOriginalLimitMap_projection,awayIntegralLevelOriginalLimitLeg,
    awayIntegralLevelOriginalStageMap_principalThree,awayPrincipalThreeOriginalLimitAction_projection]

theorem awayIntegralLevelOriginalLimitAction_principalThree
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    (awayIntegralLevelOriginalLimitAction p hp hp5 (awayPrincipalThreeToIntegralLevel p hp g)).asIso.hom.left =
      (awayPrincipalThreeOriginalLimitAction p hp hp5 g).asIso.hom.left :=
  awayIntegralLevelOriginalLimitMap_principalThree p hp hp5 g

end VasiuICM
#print axioms VasiuICM.awayIntegralLevelOriginalLimitMap_principalThree
#print axioms VasiuICM.awayIntegralLevelOriginalLimitAction_principalThree
