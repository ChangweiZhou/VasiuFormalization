import RequestProject.Vasiu.OriginalCyclicKernelFiniteWeightedSquare
import RequestProject.Vasiu.OriginalCyclicWeightedResidueConditions

/-! Restricted represented conjugation on abstract ORIGINAL finite source
and target indices. Isolating this application avoids unfolding the selected
degree-raised index and all residue arithmetic in a single declaration. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (g g' : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
variable (h : weightedDiagonalTwo d * (awayPrincipalThreeIntegralMatrixHom p hp g').val.val =
  (awayPrincipalThreeIntegralMatrixHom p hp g).val.val * weightedDiagonalTwo d)
variable (j k : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
variable (D : OriginalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) j.val)
variable (F : OriginalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) k.val)
variable (hj : j.val.val = d*(3*N)) (hk : k.val.val = 3*N)
include h

theorem awayPrincipalThreeCyclic_originalFiniteIntertwining :
    originalReductionKernelMap ((basePrime p hp).localRing)
      (i := (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val)
      j.property (dvd_refl 3) D (awayPrincipalThreeOriginalIndexResidue p hp hp5 j g⁻¹) ≫
      originalCyclicOutgoingMap ((basePrime p hp).localRing) D d N hd hj F hk =
    originalCyclicOutgoingMap ((basePrime p hp).localRing) D d N hd hj F hk ≫
      originalReductionKernelMap ((basePrime p hp).localRing)
        (i := (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val)
        k.property (dvd_refl 3) F (awayPrincipalThreeOriginalIndexResidue p hp hp5 k g'⁻¹) := by
  have hkm : k.val.val ∣ d*(3*N) := ⟨d, by rw [hk]; ring⟩
  exact originalCyclicKernel_finiteWeighted_square ((basePrime p hp).localRing)
    (i := (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val)
    (j := j.val) (k := k.val)
    j.property (dvd_refl 3) D (awayPrincipalThreeOriginalIndexResidue p hp hp5 j g⁻¹)
    d N hd hj (originalCyclicWeightedResidueMatrix p hp hp5 d N j hj g')
    (originalCyclicWeightedResidue_triangular p hp hp5 d N j hj g g' h)
    (originalCyclicWeightedResidue_relation p hp hp5 d N j hj g g' h)
    (originalCyclicWeightedResidue_three p hp hp5 d N j hj g')
    k.property F (awayPrincipalThreeOriginalIndexResidue p hp hp5 k g'⁻¹) hk
    (originalCyclicWeightedResidue_target p hp hp5 d N j hj g' k hk hkm)

end VasiuICM
#print axioms VasiuICM.awayPrincipalThreeCyclic_originalFiniteIntertwining
