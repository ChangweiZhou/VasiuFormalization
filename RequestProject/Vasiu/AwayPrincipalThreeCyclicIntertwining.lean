import RequestProject.Vasiu.AwayPrincipalThreeCyclicFiniteIntertwining
import RequestProject.Vasiu.AwayPrincipalThreeCyclicIntertwiningReceiver

/-! Actual restricted principal-three/degree intertwining on the SAME
original affine limit. The literal represented weighted-matrix equation
produces every finite square; none is an extra premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (d : ℕ) (hd : 2 ≤ d)
variable (hu : IsUnit (d : CoordinateRing ((basePrime p hp).localRing)))
variable (g g' : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
variable (h : weightedDiagonalTwo d * (awayPrincipalThreeIntegralMatrixHom p hp g').val.val =
  (awayPrincipalThreeIntegralMatrixHom p hp g).val.val * weightedDiagonalTwo d)
include h in
theorem awayPrincipalThreeCyclic_intertwining :
    (awayPrincipalThreeOriginalLimitAction p hp hp5 g).asIso.hom.left ≫
      originalCyclicOutgoingLimitMap ((basePrime p hp).localRing) d hd hu =
    originalCyclicOutgoingLimitMap ((basePrime p hp).localRing) d hd hu ≫
      (awayPrincipalThreeOriginalLimitAction p hp hp5 g').asIso.hom.left := by
  apply awayPrincipalThreeCyclic_intertwining_of_finiteRelation p hp hp5 d hd hu g g'
  intro i
  exact awayPrincipalThreeCyclic_finiteIntertwining p hp hp5 d hd hu g g' h i

end VasiuICM
#print axioms VasiuICM.awayPrincipalThreeCyclic_intertwining
