import RequestProject.Vasiu.AwayPrincipalThreeOriginalLimitAction
import RequestProject.Vasiu.OriginalCompatibleKernelActionCompositionReadback

/-! The original away-integral principal-three action reads back at EVERY
original finite index as the inverse matrix residue action, on the same scheme. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance actualArithmeticReadbackCompatibleKernelGroup :
    Group (OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing)) :=
  originalCompatibleThreeKernelGroupStructure ((basePrime p hp).localRing)
local instance actualArithmeticReadbackCompatibleKernelMulOne :
    MulOne (OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing)) :=
  (originalCompatibleThreeKernelGroupStructure ((basePrime p hp).localRing)).toDivInvMonoid.toMonoid.toMulOneClass.toMulOne

@[reassoc] theorem awayPrincipalThreeOriginalLimitAction_projection
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    (awayPrincipalThreeOriginalLimitAction p hp hp5 g).asIso.hom.left ≫
        originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i =
      originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i ≫
        originalReductionKernelMap ((basePrime p hp).localRing)
          (i := (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val)
          i.property (dvd_refl 3)
          (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property)
          (awayPrincipalThreeOriginalIndexResidue p hp hp5 i g⁻¹) := by
  have hh := originalCompatibleKernelLimitAction_comp_projection ((basePrime p hp).localRing)
    (awayPrincipalThreeCompatibleKernelHom p hp hp5) g i
  rw [awayPrincipalThreeCompatibleKernelHom_eval] at hh
  exact hh

end VasiuICM
#print axioms VasiuICM.awayPrincipalThreeOriginalLimitAction_projection
