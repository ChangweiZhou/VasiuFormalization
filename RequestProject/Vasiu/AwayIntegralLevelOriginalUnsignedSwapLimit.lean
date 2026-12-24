import RequestProject.Vasiu.AwayIntegralLevelOriginalLimitAction
import RequestProject.Vasiu.AwayIntegralLevelOriginalUnsignedSwapStage
import RequestProject.Vasiu.OriginalPrescribedSwapLimitMap

/-! The actual represented unsigned permutation matrix acts as the already
constructed exchanged-marking map on the SAME original limit. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

theorem awayIntegralLevelOriginalLimitMap_unsignedSwap :
    awayIntegralLevelOriginalLimitMap p hp hp5 (awayIntegralLevelUnsignedSwap p hp) =
      originalPrescribedSwapLimitMap ((basePrime p hp).localRing) := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit ((basePrime p hp).localRing)).hom_ext
  intro i
  change awayIntegralLevelOriginalLimitMap p hp hp5 (awayIntegralLevelUnsignedSwap p hp) ≫
    originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i.unop =
    originalPrescribedSwapLimitMap ((basePrime p hp).localRing) ≫
      originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i.unop
  rw [awayIntegralLevelOriginalLimitMap_projection,awayIntegralLevelOriginalLimitLeg,
    awayIntegralLevelOriginalStageMap_unsignedSwap,originalPrescribedSwapLimitMap_projection,
    originalPrescribedSwapLimitLeg]

theorem awayIntegralLevelOriginalLimitAction_unsignedSwap :
    (awayIntegralLevelOriginalLimitAction p hp hp5 (awayIntegralLevelUnsignedSwap p hp)).asIso.hom.left =
      originalPrescribedSwapLimitMap ((basePrime p hp).localRing) :=
  awayIntegralLevelOriginalLimitMap_unsignedSwap p hp hp5

end VasiuICM
#print axioms VasiuICM.awayIntegralLevelOriginalLimitMap_unsignedSwap
#print axioms VasiuICM.awayIntegralLevelOriginalLimitAction_unsignedSwap
