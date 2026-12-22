import RequestProject.Vasiu.UniversalPrescribedThreePowerFiniteEtale
import RequestProject.Vasiu.UniversalPrescribedThreePowerDiagram

/-! Every actual transition of the prescribed-level diagram is étale.
This is derived from the two produced étale coefficient maps and their
literal over-base equality, not from finite-surjective point lifting alone. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem prescribedThreePowerTransitionMap_etale (r : ℕ) :
    Etale (prescribedThreePowerTransitionMap R r) := by
  letI : Etale (prescribedThreePowerAlgebra R r).baseMap :=
    (prescribedThreePowerAlgebra R r).baseMap_finiteEtale.2
  letI : Etale (prescribedThreePowerAlgebra R (r+1)).baseMap :=
    (prescribedThreePowerAlgebra R (r+1)).baseMap_finiteEtale.2
  letI : Etale (prescribedThreePowerTransitionMap R r ≫
      (prescribedThreePowerAlgebra R r).baseMap) := by
    rw [prescribedThreePowerTransitionMap_over]
    infer_instance
  exact Etale.of_comp (prescribedThreePowerTransitionMap R r)
    (prescribedThreePowerAlgebra R r).baseMap

theorem prescribedThreePowerTransition_spec_etale (r : ℕ) :
    Etale (Spec.map (CommRingCat.ofHom (prescribedThreePowerTransition R r).toRingHom)) := by
  rw [prescribedThreePowerTransition_spec]
  exact prescribedThreePowerTransitionMap_etale R r

theorem prescribedThreePowerTransitionLE_etale {i j : ℕ} (h : i ≤ j) :
    Etale (prescribedThreePowerTransitionLE R h) := by
  letI : Etale (prescribedThreePowerAlgebra R i).baseMap :=
    (prescribedThreePowerAlgebra R i).baseMap_finiteEtale.2
  letI : Etale (prescribedThreePowerAlgebra R j).baseMap :=
    (prescribedThreePowerAlgebra R j).baseMap_finiteEtale.2
  letI : Etale (prescribedThreePowerTransitionLE R h ≫
      (prescribedThreePowerAlgebra R i).baseMap) := by
    rw [prescribedThreePowerTransitionLE_over]
    infer_instance
  exact Etale.of_comp (prescribedThreePowerTransitionLE R h)
    (prescribedThreePowerAlgebra R i).baseMap

theorem prescribedThreePowerTransitionLE_finiteEtale_surjective {i j : ℕ} (h : i ≤ j) :
    IsFinite (prescribedThreePowerTransitionLE R h) ∧
    Etale (prescribedThreePowerTransitionLE R h) ∧
    Surjective (prescribedThreePowerTransitionLE R h) :=
  ⟨(prescribedThreePowerTransitionLE_finite_surjective R h).1,
    prescribedThreePowerTransitionLE_etale R h,
    (prescribedThreePowerTransitionLE_finite_surjective R h).2⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransitionMap_etale
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransition_spec_etale
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransitionLE_finiteEtale_surjective
