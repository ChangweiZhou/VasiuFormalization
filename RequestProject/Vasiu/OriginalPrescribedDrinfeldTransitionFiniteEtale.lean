import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransition
import RequestProject.Vasiu.OriginalPrescribedDrinfeldFiniteEtale

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Finite étaleness of the literal prescribed divisibility transition.
Both stage properties are produced; its literal over-base square supplies
cancellation. No transition-surjectivity assertion is made. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
variable {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

theorem originalPrescribedDrinfeldTransitionMap_finiteEtale :
    IsFinite (originalPrescribedDrinfeldTransitionMap R hij hthree D E) ∧
      Etale (originalPrescribedDrinfeldTransitionMap R hij hthree D E) := by
  have hthreej : 3 ∣ j.val := hthree.trans (show i.val ∣ j.val from hij)
  letI : IsFinite D.baseMap := (D.baseMap_finiteEtale hthree).1
  letI : Etale D.baseMap := (D.baseMap_finiteEtale hthree).2
  letI : IsFinite E.baseMap := (E.baseMap_finiteEtale hthreej).1
  letI : Etale E.baseMap := (E.baseMap_finiteEtale hthreej).2
  let f := originalPrescribedDrinfeldTransitionMap R hij hthree D E
  have ho : f ≫ D.baseMap = E.baseMap :=
    originalPrescribedDrinfeldTransitionMap_over R hij hthree D E
  letI : IsFinite (f ≫ D.baseMap) := by rw [ho]; infer_instance
  letI : Etale (f ≫ D.baseMap) := by rw [ho]; infer_instance
  exact ⟨IsFinite.of_comp f D.baseMap, Etale.of_comp f D.baseMap⟩

theorem originalPrescribedDrinfeldTransition_spec_finiteEtale :
    IsFinite (Spec.map (CommRingCat.ofHom
      (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom)) ∧
    Etale (Spec.map (CommRingCat.ofHom
      (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom)) := by
  rw [originalPrescribedDrinfeldTransition_spec]
  exact originalPrescribedDrinfeldTransitionMap_finiteEtale R hij hthree D E

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldTransitionMap_finiteEtale
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldTransition_spec_finiteEtale
