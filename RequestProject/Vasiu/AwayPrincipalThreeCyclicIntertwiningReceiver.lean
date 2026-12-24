import RequestProject.Vasiu.OriginalCyclicLimitIntertwiningReceiver
import RequestProject.Vasiu.AwayPrincipalThreeOriginalLimitActionReadback

/-! Exact represented principal-three intertwining receiver on the SAME
limit. Inverse residues are retained at every finite level. The finite square
premise must still be produced from restricted conjugation geometry. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (d : ℕ) (hd : 2 ≤ d) (hu : IsUnit (d : CoordinateRing ((basePrime p hp).localRing)))

def awayPrincipalThreeInverseResidueStageMap
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    (originalPrescribedDrinfeldDiagram ((basePrime p hp).localRing)).obj (op i) ⟶ (originalPrescribedDrinfeldDiagram ((basePrime p hp).localRing)).obj (op i) :=
  originalReductionKernelMap ((basePrime p hp).localRing) (i := (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val)
    i.property (dvd_refl 3) (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property)
    (awayPrincipalThreeOriginalIndexResidue p hp hp5 i g⁻¹)

def AwayPrincipalThreeCyclicFiniteRelation
    (g g' : generalLinearTwoAwayFromPPrincipalLevel p hp 3) : Prop :=
  ∀ i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing),
    awayPrincipalThreeInverseResidueStageMap p hp hp5 g (originalThreeLevelDegreeRaise ((basePrime p hp).localRing) d hd hu i) ≫
      originalCyclicRaisedStageMap ((basePrime p hp).localRing) d hd hu i =
    originalCyclicRaisedStageMap ((basePrime p hp).localRing) d hd hu i ≫ awayPrincipalThreeInverseResidueStageMap p hp hp5 g' i

theorem awayPrincipalThreeCyclic_intertwining_of_finiteRelation
    (g g' : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
    (hfinite : AwayPrincipalThreeCyclicFiniteRelation p hp hp5 d hd hu g g') :
    (awayPrincipalThreeOriginalLimitAction p hp hp5 g).asIso.hom.left ≫
      originalCyclicOutgoingLimitMap ((basePrime p hp).localRing) d hd hu =
    originalCyclicOutgoingLimitMap ((basePrime p hp).localRing) d hd hu ≫
      (awayPrincipalThreeOriginalLimitAction p hp hp5 g').asIso.hom.left :=
  originalCyclicLimit_intertwining ((basePrime p hp).localRing) d hd hu
    (awayPrincipalThreeOriginalLimitAction p hp hp5 g).asIso.hom.left
    (awayPrincipalThreeOriginalLimitAction p hp hp5 g').asIso.hom.left
    (awayPrincipalThreeInverseResidueStageMap p hp hp5 g)
    (awayPrincipalThreeInverseResidueStageMap p hp hp5 g')
    (awayPrincipalThreeOriginalLimitAction_projection p hp hp5 g)
    (awayPrincipalThreeOriginalLimitAction_projection p hp hp5 g') hfinite

end VasiuICM
#print axioms VasiuICM.awayPrincipalThreeCyclic_intertwining_of_finiteRelation
