import RequestProject.Vasiu.OriginalPrincipalThreeNormalizedIndexResidues
import RequestProject.Vasiu.OriginalPrincipalThreeWeightedLabelRelation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The exact weighted equation after normalization of the original finite
index. Both matrices are the actual inverse-action residues. -/
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (j : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))

theorem originalPrincipalThree_normalizedWeighted_relation
    (g g' : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
    (d m : ℕ) (hm : m ≠ 0) (hmj : m ∣ j.val.val)
    (h : weightedDiagonalTwo d * (awayPrincipalThreeIntegralMatrixHom p hp g').val.val =
      (awayPrincipalThreeIntegralMatrixHom p hp g).val.val * weightedDiagonalTwo d) :
    DrinfeldMatrixIndex.degreeDiagonal d *
        (Matrix.GeneralLinearGroup.map (ZMod.castHom hmj (ZMod m))
          (awayPrincipalThreeOriginalIndexResidue p hp hp5 j g'⁻¹).val).val =
      (Matrix.GeneralLinearGroup.map (ZMod.castHom hmj (ZMod m))
          (awayPrincipalThreeOriginalIndexResidue p hp hp5 j g⁻¹).val).val *
        DrinfeldMatrixIndex.degreeDiagonal d := by
  rw [originalPrincipalThree_indexResidue_reduce p hp hp5 j g'⁻¹ m hm hmj,
    originalPrincipalThree_indexResidue_reduce p hp hp5 j g⁻¹ m hm hmj]
  simpa only [map_inv] using!
    originalPrincipalThree_weightedLabel_inverse_relation p hp d g g' m hm
      (Nat.Coprime.of_dvd_left hmj
        (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 j.val)) h

end VasiuICM
#print axioms VasiuICM.originalPrincipalThree_normalizedWeighted_relation
