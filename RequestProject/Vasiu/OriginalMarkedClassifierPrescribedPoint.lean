import RequestProject.Vasiu.OriginalMarkedClassifierProjectedBasis
import RequestProject.Vasiu.OriginalPrescribedDrinfeldBasisClassifier

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual prescribed higher-level points over the NEW classifier coefficient
map. The existing R0-algebra on T is retained; only the coefficient algebra is
introduced locally from the produced classifier map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
variable (M : OriginalMarkedFamily T)

theorem exists_classifierPrescribedPoint
    {i : UnitDrinfeldLevel R0} (D : OriginalPrescribedDrinfeldAlgebra R0 i)
    (U V : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (hb : M.family.toCommGroupSchemeOver.IsDrinfeldBasisOver i.val (𝟙 _) U V)
    (hU : M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (i.val/3) U = M.first)
    (hV : M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (i.val/3) V = M.second) :
    ∃ l : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of D.carrier),
      l ≫ D.baseMap = Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom) ∧
      l ≫ D.first.val = (classifierProjectedSection R0 M U).val ∧
      l ≫ D.second.val = (classifierProjectedSection R0 M V).val := by
  letI : Algebra (CoordinateRing R0) T := (classifierAlgHom R0 M).toRingHom.toAlgebra
  exact exists_originalPrescribedDrinfeld_point_of_basis R0 T D
    (classifierProjectedSection R0 M U) (classifierProjectedSection R0 M V)
    (classifierProjected_isDrinfeldBasis R0 M i.val U V hb)
    (classifierProjected_lower_first R0 M (i.val/3) U hU)
    (classifierProjected_lower_second R0 M (i.val/3) V hV)

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.exists_classifierPrescribedPoint
