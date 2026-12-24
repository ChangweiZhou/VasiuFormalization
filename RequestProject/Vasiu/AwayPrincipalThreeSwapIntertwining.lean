import RequestProject.Vasiu.OriginalSwapLimitIntertwining
import RequestProject.Vasiu.AwayPrincipalThreeSwapFiniteIntertwining
import RequestProject.Vasiu.AwayPrincipalThreeCyclicIntertwiningReceiver

/-! Restricted integral conjugation by the actual unsigned swap on the SAME
original limit. Every finite relation is supplied by the proved original-stage
classifier square, not by an action-presentation premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

theorem awayPrincipalThreeSwap_intertwining
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    (awayPrincipalThreeOriginalLimitAction p hp hp5 g).asIso.hom.left ≫
      originalPrescribedSwapLimitMap ((basePrime p hp).localRing) =
    originalPrescribedSwapLimitMap ((basePrime p hp).localRing) ≫
      (awayPrincipalThreeOriginalLimitAction p hp hp5
        (originalPrincipalThreeUnsignedSwapConjugate p hp hp5 g)).asIso.hom.left :=
  originalSwapLimit_intertwining ((basePrime p hp).localRing)
    (awayPrincipalThreeOriginalLimitAction p hp hp5 g).asIso.hom.left
    (awayPrincipalThreeOriginalLimitAction p hp hp5
      (originalPrincipalThreeUnsignedSwapConjugate p hp hp5 g)).asIso.hom.left
    (awayPrincipalThreeInverseResidueStageMap p hp hp5 g)
    (awayPrincipalThreeInverseResidueStageMap p hp hp5
      (originalPrincipalThreeUnsignedSwapConjugate p hp hp5 g))
    (awayPrincipalThreeOriginalLimitAction_projection p hp hp5 g)
    (awayPrincipalThreeOriginalLimitAction_projection p hp hp5
      (originalPrincipalThreeUnsignedSwapConjugate p hp hp5 g))
    (fun i => awayPrincipalThreeSwap_finiteIntertwining p hp hp5 g i
      (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property))

end VasiuICM
#print axioms VasiuICM.awayPrincipalThreeSwap_intertwining
