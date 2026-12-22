import RequestProject.Vasiu.OriginalPrincipalThreeWeightedDiagonalResidues
import RequestProject.Vasiu.AwayPrincipalThreeCompatibleKernelHom

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual inverse-residue action at an original index has the required
triangular degree reduction and trivial mod-three reduction. -/
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (j : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))

theorem originalPrincipalThree_indexResidue_reduce
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
    (d : ℕ) (hd : d ≠ 0) (hdj : d ∣ j.val.val) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom hdj (ZMod d))
      (awayPrincipalThreeOriginalIndexResidue p hp hp5 j g).val =
    awayIntegralMatrixResidue p hp d hd
      (Nat.Coprime.of_dvd_left hdj
        (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 j.val))
      (awayPrincipalThreeIntegralMatrixHom p hp g) :=
  awayIntegralMatrixResidue_reduce p hp d j.val.val hd
    (by have := j.val.two_le; omega) _ _ hdj _

theorem originalPrincipalThree_inverseIndexResidue_lowerLeft
    (g g' : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
    (d : ℕ) (hd : d ≠ 0) (hdj : d ∣ j.val.val)
    (h : weightedDiagonalTwo d * (awayPrincipalThreeIntegralMatrixHom p hp g').val.val =
      (awayPrincipalThreeIntegralMatrixHom p hp g).val.val * weightedDiagonalTwo d) :
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hdj (ZMod d))
      (awayPrincipalThreeOriginalIndexResidue p hp hp5 j g⁻¹).val).val 1 0 = 0 := by
  rw [originalPrincipalThree_indexResidue_reduce p hp hp5 j g⁻¹ d hd hdj]
  have hdp := Nat.Coprime.of_dvd_left hdj
    (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 j.val)
  have hh := originalPrincipalThree_weightedDiagonal_inverse_residue p hp d g g' d hd hdp h
  have hz := weightedDiagonalTwo_relation_lowerLeft d _ _ hh
  simpa only [map_inv, ZMod.natCast_self, zero_mul] using! hz

theorem originalPrincipalThree_inverseIndexResidue_three
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom j.property (ZMod 3))
      (awayPrincipalThreeOriginalIndexResidue p hp hp5 j g⁻¹).val = 1 :=
  (awayPrincipalThreeOriginalIndexResidue p hp hp5 j g⁻¹).property

end VasiuICM
#print axioms VasiuICM.originalPrincipalThree_indexResidue_reduce
#print axioms VasiuICM.originalPrincipalThree_inverseIndexResidue_lowerLeft
#print axioms VasiuICM.originalPrincipalThree_inverseIndexResidue_three
