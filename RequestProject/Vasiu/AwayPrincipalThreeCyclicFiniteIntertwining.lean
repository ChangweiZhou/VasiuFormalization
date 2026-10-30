import RequestProject.Vasiu.AwayPrincipalThreeCyclicOriginalFiniteIntertwining
import RequestProject.Vasiu.OriginalCyclicRaisedStageMaps

/-! Actual represented restricted diagonal conjugation at every ORIGINAL
finite stage. The degree residue, mod-three identity, weighted equation and
target residue are all produced from Dg'=gD for two actual principal-three
integral elements. No finite square or normalizer premise is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (d : ℕ) (hd : 2 ≤ d)
variable (hu : IsUnit (d : CoordinateRing ((basePrime p hp).localRing)))
variable (g g' : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
variable (h : weightedDiagonalTwo d * (awayPrincipalThreeIntegralMatrixHom p hp g').val.val =
  (awayPrincipalThreeIntegralMatrixHom p hp g).val.val * weightedDiagonalTwo d)
include h

theorem awayPrincipalThreeCyclic_finiteIntertwining
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    originalReductionKernelMap ((basePrime p hp).localRing)
      (i := (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val)
      (originalThreeLevelDegreeRaise ((basePrime p hp).localRing) d hd hu i).property (dvd_refl 3)
      (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) (originalThreeLevelDegreeRaise ((basePrime p hp).localRing) d hd hu i).val
        (originalThreeLevelDegreeRaise ((basePrime p hp).localRing) d hd hu i).property)
      (awayPrincipalThreeOriginalIndexResidue p hp hp5 (originalThreeLevelDegreeRaise ((basePrime p hp).localRing) d hd hu i) g⁻¹) ≫
      originalCyclicRaisedStageMap ((basePrime p hp).localRing) d hd hu i =
    originalCyclicRaisedStageMap ((basePrime p hp).localRing) d hd hu i ≫
      originalReductionKernelMap ((basePrime p hp).localRing) (i := (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val)
        i.property (dvd_refl 3) (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property)
        (awayPrincipalThreeOriginalIndexResidue p hp hp5 i g'⁻¹) := by
  letI : NeZero d := ⟨by omega⟩
  letI := originalThreeLevel_div_three_neZero ((basePrime p hp).localRing) i
  exact awayPrincipalThreeCyclic_originalFiniteIntertwining p hp hp5 d (i.val.val/3) hd g g' h
    (originalThreeLevelDegreeRaise ((basePrime p hp).localRing) d hd hu i) i
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing)
      (originalThreeLevelDegreeRaise ((basePrime p hp).localRing) d hd hu i).val
      (originalThreeLevelDegreeRaise ((basePrime p hp).localRing) d hd hu i).property)
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property)
    (originalThreeLevelDegreeRaise_cyclicIndex ((basePrime p hp).localRing) d hd hu i)
    (originalThreeLevel_eq_three_mul_div ((basePrime p hp).localRing) i)

end VasiuICM
#print axioms VasiuICM.awayPrincipalThreeCyclic_finiteIntertwining
