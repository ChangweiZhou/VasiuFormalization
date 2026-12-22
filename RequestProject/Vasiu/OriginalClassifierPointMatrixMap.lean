import RequestProject.Vasiu.DrinfeldMatrixSectionMapReadback
import RequestProject.Vasiu.OriginalMarkedClassifierProjectedCombinations
import RequestProject.Vasiu.OriginalPrescribedDrinfeldPointsExt

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Symbolic classifier-point matrix readback. Only the literal already
proved coefficient and two section equations are consumed; the chosen
classifier's matrix compatibility is itself proved, not assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
variable {T : Type} [CommRing T] [Algebra R T] (M : OriginalMarkedFamily T)
  (f : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of D.carrier))
  (U V : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) M.family.hom)
  (hc : f ≫ D.baseMap = Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom))
  (hU : f ≫ D.first.val = (classifierProjectedSection R M U).val)
  (hV : f ≫ D.second.val = (classifierProjectedSection R M V).val)
  {n : ℕ} [NeZero n] (C : Matrix (Fin 2) (Fin 2) (ZMod n))

include hc hU hV in
theorem classifierPoint_matrixFirst_map :
    f ≫ ((universalAbelianScheme R).toCommGroupSchemeOver.matrixFirstSection
      D.baseMap D.first D.second C).val =
    (classifierProjectedSection R M
      (M.family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _) U V C)).val := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  have h := G.linComb_map_readback D.baseMap
    (Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom)) f hc
    D.first D.second (classifierProjectedSection R M U) (classifierProjectedSection R M V)
    hU hV (C 0 0).val (C 1 0).val
  exact h.trans (congrArg Subtype.val (classifierProjected_matrixFirst R M U V C)).symm

include hc hU hV in
theorem classifierPoint_matrixSecond_map :
    f ≫ ((universalAbelianScheme R).toCommGroupSchemeOver.matrixSecondSection
      D.baseMap D.first D.second C).val =
    (classifierProjectedSection R M
      (M.family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _) U V C)).val := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  have h := G.linComb_map_readback D.baseMap
    (Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom)) f hc
    D.first D.second (classifierProjectedSection R M U) (classifierProjectedSection R M V)
    hU hV (C 0 1).val (C 1 1).val
  exact h.trans (congrArg Subtype.val (classifierProjected_matrixSecond R M U V C)).symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPoint_matrixFirst_map
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPoint_matrixSecond_map
