import RequestProject.Vasiu.GeneralLinearResidueMapComposition
import RequestProject.Vasiu.OriginalPrincipalThreeWeightedIndexReduction

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Collapse the degree-normalized residue modulus back to the ORIGINAL
index residue. The comparison is in GL matrices, never in chosen stage rings. -/
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (j : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))

theorem originalPrincipalThree_normalizedIndexResidue_reduce
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
    (m k : ℕ) (hmj : m ∣ j.val.val) (hkm : k ∣ m) (hk : k ≠ 0) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom hkm (ZMod k))
      (Matrix.GeneralLinearGroup.map (ZMod.castHom hmj (ZMod m))
        (awayPrincipalThreeOriginalIndexResidue p hp hp5 j g).val) =
    awayIntegralMatrixResidue p hp k hk
      (Nat.Coprime.of_dvd_left (hkm.trans hmj)
        (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 j.val))
      (awayPrincipalThreeIntegralMatrixHom p hp g) := by
  rw [generalLinearResidueMap_comp hkm hmj (hkm.trans hmj)]
  exact originalPrincipalThree_indexResidue_reduce p hp hp5 j g k hk (hkm.trans hmj)

theorem originalPrincipalThree_normalizedIndexResidue_target
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
    (m k : ℕ) (hmj : m ∣ j.val.val) (hkm : k ∣ m)
    (hki : k ∣ i.val.val) (hk : k ≠ 0) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom hkm (ZMod k))
      (Matrix.GeneralLinearGroup.map (ZMod.castHom hmj (ZMod m))
        (awayPrincipalThreeOriginalIndexResidue p hp hp5 j g).val) =
    Matrix.GeneralLinearGroup.map (ZMod.castHom hki (ZMod k))
      (awayPrincipalThreeOriginalIndexResidue p hp hp5 i g).val := by
  rw [originalPrincipalThree_normalizedIndexResidue_reduce p hp hp5 j g m k hmj hkm hk,
    originalPrincipalThree_indexResidue_reduce p hp hp5 i g k hk hki]

 theorem originalPrincipalThree_normalizedInverseResidue_lowerLeft
    (g g' : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
    (d m : ℕ) (hd : d ≠ 0) (hmj : m ∣ j.val.val) (hdm : d ∣ m)
    (h : weightedDiagonalTwo d * (awayPrincipalThreeIntegralMatrixHom p hp g').val.val =
      (awayPrincipalThreeIntegralMatrixHom p hp g).val.val * weightedDiagonalTwo d) :
    (Matrix.GeneralLinearGroup.map (ZMod.castHom hdm (ZMod d))
      (Matrix.GeneralLinearGroup.map (ZMod.castHom hmj (ZMod m))
        (awayPrincipalThreeOriginalIndexResidue p hp hp5 j g⁻¹).val)).val 1 0 = 0 := by
  rw [generalLinearResidueMap_comp hdm hmj (hdm.trans hmj)]
  exact originalPrincipalThree_inverseIndexResidue_lowerLeft p hp hp5 j g g' d hd
    (hdm.trans hmj) h

 theorem originalPrincipalThree_normalizedInverseResidue_three
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
    (m : ℕ) (hmj : m ∣ j.val.val) (hthree : 3 ∣ m) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom hthree (ZMod 3))
      (Matrix.GeneralLinearGroup.map (ZMod.castHom hmj (ZMod m))
        (awayPrincipalThreeOriginalIndexResidue p hp hp5 j g⁻¹).val) = 1 := by
  rw [generalLinearResidueMap_comp hthree hmj j.property]
  exact originalPrincipalThree_inverseIndexResidue_three p hp hp5 j g

end VasiuICM
#print axioms VasiuICM.originalPrincipalThree_normalizedIndexResidue_target
#print axioms VasiuICM.originalPrincipalThree_normalizedInverseResidue_lowerLeft
#print axioms VasiuICM.originalPrincipalThree_normalizedInverseResidue_three
