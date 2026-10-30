import RequestProject.Vasiu.AwayIntegralScalarWeightedRelation

/-! Literal full-index normalization and reduction in the original diagram. -/
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
variable (i j : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
variable (hij : i ≤ j) (m n : ℕ) (hm : j.val.val=m) (hn : i.val.val=n) (hnm : n∣m)

include hij in
theorem awayIntegralOriginalIndexResidue_normalized_reduction :
    (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hm.symm) (ZMod m))
      (awayIntegralLevelOriginalIndexResidue p hp hp5 j g)).val.map
        (ZMod.castHom hnm (ZMod n)) =
    (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hn.symm) (ZMod n))
      (awayIntegralLevelOriginalIndexResidue p hp hp5 i g)).val := by
  have hnj : n∣j.val.val := hnm.trans (dvd_of_eq hm.symm)
  have hGL : Matrix.GeneralLinearGroup.map (ZMod.castHom hnm (ZMod n))
      (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hm.symm) (ZMod m))
        (awayIntegralLevelOriginalIndexResidue p hp hp5 j g)) =
      Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hn.symm) (ZMod n))
        (awayIntegralLevelOriginalIndexResidue p hp hp5 i g) := by
    rw [generalLinearResidueMap_comp hnm (dvd_of_eq hm.symm) hnj]
    rw [← generalLinearResidueMap_comp (dvd_of_eq hn.symm) hij hnj]
    rw [awayIntegralLevelOriginalIndexResidue_compatible p hp hp5 g hij]
  exact congrArg Units.val hGL

end VasiuICM
#print axioms VasiuICM.awayIntegralOriginalIndexResidue_normalized_reduction
