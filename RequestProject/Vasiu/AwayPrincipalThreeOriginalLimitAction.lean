import RequestProject.Vasiu.AwayPrincipalThreeCompatibleKernelHom
import RequestProject.Vasiu.OriginalCompatibleKernelLimitAction

/-! The ORIGINAL represented principal-three integral away-from-p subgroup
acts by actual base-preserving automorphisms on the SAME literal original
prescribed affine limit. The action reaches every original level, with exact
residue readback. No full adelic action or group isomorphism is claimed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance actualArithmeticActionCompatibleKernelGroup :
    Group (OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing)) :=
  originalCompatibleThreeKernelGroupStructure ((basePrime p hp).localRing)
local instance actualArithmeticActionCompatibleKernelMulOne :
    MulOne (OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing)) :=
  (originalCompatibleThreeKernelGroupStructure ((basePrime p hp).localRing)).toDivInvMonoid.toMonoid.toMulOneClass.toMulOne

def awayPrincipalThreeOriginalLimitAction :
    generalLinearTwoAwayFromPPrincipalLevel p hp 3 →*
      Aut (Over.mk (originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing))) :=
  (originalCompatibleKernelLimitAction ((basePrime p hp).localRing)).comp
    (awayPrincipalThreeCompatibleKernelHom p hp hp5)

@[reassoc] theorem awayPrincipalThreeOriginalLimitAction_over
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    (awayPrincipalThreeOriginalLimitAction p hp hp5 g).asIso.hom.left ≫
      originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing) =
      originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing) :=
  originalCompatibleKernelLimitAction_over ((basePrime p hp).localRing)
    (awayPrincipalThreeCompatibleKernelHom p hp hp5 g)

end VasiuICM
#print axioms VasiuICM.awayPrincipalThreeOriginalLimitAction
#print axioms VasiuICM.awayPrincipalThreeOriginalLimitAction_over
