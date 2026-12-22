import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Identity and composition of the SAME prescribed transition, from its
proved unique lifting property into the original cut. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

theorem originalPrescribedDrinfeldTransitionMap_refl
    (i : UnitDrinfeldLevel R) (hthree : 3 ∣ i.val)
    (D : OriginalPrescribedDrinfeldAlgebra R i) :
    originalPrescribedDrinfeldTransitionMap R (le_refl i) hthree D D = 𝟙 _ := by
  symm
  apply originalPrescribedDrinfeldTransitionMap_unique
  simp only [originalPrescribedParameterMap,Category.id_comp,
    LevelModuli.PrincipalLevelTower.transition_refl,Category.comp_id]
  exact (Category.comp_id D.cutMap).symm

theorem originalPrescribedDrinfeldTransitionMap_comp
    {i j k : UnitDrinfeldLevel R} (hij : i ≤ j) (hjk : j ≤ k)
    (hi : 3 ∣ i.val) (hj : 3 ∣ j.val)
    (D : OriginalPrescribedDrinfeldAlgebra R i)
    (E : OriginalPrescribedDrinfeldAlgebra R j)
    (F : OriginalPrescribedDrinfeldAlgebra R k) :
    originalPrescribedDrinfeldTransitionMap R hjk hj E F ≫
      originalPrescribedDrinfeldTransitionMap R hij hi D E =
      originalPrescribedDrinfeldTransitionMap R (hij.trans hjk) hi D F := by
  apply originalPrescribedDrinfeldTransitionMap_unique
  rw [Category.assoc,originalPrescribedDrinfeldTransitionMap_cut]
  change _ ≫ (E.cutMap ≫ (universalDrinfeldTower R).transition hij) =
    F.cutMap ≫ (universalDrinfeldTower R).transition (hij.trans hjk)
  rw [← Category.assoc,originalPrescribedDrinfeldTransitionMap_cut]
  change (F.cutMap ≫ (universalDrinfeldTower R).transition hjk) ≫
      (universalDrinfeldTower R).transition hij = _
  rw [Category.assoc,LevelModuli.PrincipalLevelTower.transition_comp]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldTransitionMap_refl
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldTransitionMap_comp
