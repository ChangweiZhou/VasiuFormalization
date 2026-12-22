import RequestProject.Vasiu.OriginalPrincipalThreeNormalizedWeightedRelation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Opaque arithmetic certificates for the original finite intertwining
application. No native stage schemes or outgoing families enter these types. -/
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (d N : ℕ) [NeZero d] [NeZero N]
variable (j : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
variable (hj : j.val.val = d*(3*N))

def originalCyclicWeightedResidueMatrix
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    Matrix (Fin 2) (Fin 2) (ZMod (d*(3*N))) :=
  (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hj.symm) (ZMod (d*(3*N))))
    (awayPrincipalThreeOriginalIndexResidue p hp hp5 j g⁻¹).val).val

variable (g g' : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
variable (h : weightedDiagonalTwo d * (awayPrincipalThreeIntegralMatrixHom p hp g').val.val =
  (awayPrincipalThreeIntegralMatrixHom p hp g).val.val * weightedDiagonalTwo d)
include h

theorem originalCyclicWeightedResidue_triangular :
    (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_mul_right d (3*N)) (ZMod d))
      (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hj.symm) (ZMod (d*(3*N))))
        (awayPrincipalThreeOriginalIndexResidue p hp hp5 j g⁻¹).val)).val 1 0 = 0 :=
  originalPrincipalThree_normalizedInverseResidue_lowerLeft p hp hp5 j g g' d (d*(3*N))
    (NeZero.ne d) (dvd_of_eq hj.symm) (dvd_mul_right d (3*N)) h

theorem originalCyclicWeightedResidue_relation :
    DrinfeldMatrixIndex.degreeDiagonal d *
      originalCyclicWeightedResidueMatrix p hp hp5 d N j hj g' =
    originalCyclicWeightedResidueMatrix p hp hp5 d N j hj g *
      DrinfeldMatrixIndex.degreeDiagonal d := by
  exact originalPrincipalThree_normalizedWeighted_relation p hp hp5 j g g' d (d*(3*N))
    (Nat.mul_ne_zero (NeZero.ne d) (Nat.mul_ne_zero (by decide) (NeZero.ne N)))
    (dvd_of_eq hj.symm) h

omit h in
theorem originalCyclicWeightedResidue_three :
    (originalCyclicWeightedResidueMatrix p hp hp5 d N j hj g').map
      (ZMod.castHom (dvd_mul_of_dvd_right (dvd_mul_right 3 N) d) (ZMod 3)) = 1 :=
  congrArg Units.val (originalPrincipalThree_normalizedInverseResidue_three p hp hp5 j g'
    (d*(3*N)) (dvd_of_eq hj.symm) (dvd_mul_of_dvd_right (dvd_mul_right 3 N) d))

omit h in
theorem originalCyclicWeightedResidue_target
    (k : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (hk : k.val.val = 3*N) (hkm : k.val.val ∣ d*(3*N)) :
    (originalCyclicWeightedResidueMatrix p hp hp5 d N j hj g').map
      (ZMod.castHom hkm (ZMod k.val.val)) =
    (awayPrincipalThreeOriginalIndexResidue p hp hp5 k g'⁻¹).val.val := by
  have ht := originalPrincipalThree_normalizedIndexResidue_target p hp hp5 j k g'⁻¹
    (d*(3*N)) k.val.val (dvd_of_eq hj.symm) hkm (dvd_refl _)
    (by have := k.val.two_le; omega)
  rw [ZMod.castHom_self, Matrix.GeneralLinearGroup.map_id] at ht
  exact congrArg Units.val ht

end VasiuICM
#print axioms VasiuICM.originalCyclicWeightedResidue_triangular
#print axioms VasiuICM.originalCyclicWeightedResidue_relation
#print axioms VasiuICM.originalCyclicWeightedResidue_three
#print axioms VasiuICM.originalCyclicWeightedResidue_target
