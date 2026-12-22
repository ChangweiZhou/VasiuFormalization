import RequestProject.Vasiu.OriginalPrescribedDrinfeldOpenCut
import RequestProject.Vasiu.StandardModularUniversalDrinfeldEtaleTower

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Finite étaleness of the SAME original prescribed refinement. Étaleness
of the ORIGINAL chosen C package is produced by its actual basis functor;
the cut is the previously proved native three-torsion equality open cut. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
namespace OriginalPrescribedDrinfeldAlgebra
variable {R : Type} [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

theorem cutMap_isFinite : IsFinite D.cutMap := by
  apply (IsFinite.SpecMap_iff _).mpr
  change (algebraMap (universalDrinfeldPackage R i).B₀ D.carrier).Finite
  rw [RingHom.finite_algebraMap]
  infer_instance

theorem baseMap_finiteEtale (hthree : 3 ∣ i.val) :
    IsFinite D.baseMap ∧ Etale D.baseMap := by
  letI : IsFinite D.cutMap := D.cutMap_isFinite
  letI : IsOpenImmersion D.cutMap := D.cutMap_isOpenImmersion hthree
  let t := Spec.map (CommRingCat.ofHom
    (algebraMap (CoordinateRing R) (universalDrinfeldPackage R i).B₀))
  letI : IsFinite t := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr (universalDrinfeldPackage_finite R i))
  letI : Etale t := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr (universalDrinfeldPackage_etale R i))
  change IsFinite (D.cutMap ≫ t) ∧ Etale (D.cutMap ≫ t)
  exact ⟨inferInstance, inferInstance⟩

theorem coefficientSpec_finiteEtale (hthree : 3 ∣ i.val) :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) D.carrier))) ∧
    Etale (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) D.carrier))) := by
  rw [← D.baseMap_eq_spec]
  exact D.baseMap_finiteEtale hthree

end OriginalPrescribedDrinfeldAlgebra
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.OriginalPrescribedDrinfeldAlgebra.cutMap_isFinite
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.OriginalPrescribedDrinfeldAlgebra.baseMap_finiteEtale
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.OriginalPrescribedDrinfeldAlgebra.coefficientSpec_finiteEtale
