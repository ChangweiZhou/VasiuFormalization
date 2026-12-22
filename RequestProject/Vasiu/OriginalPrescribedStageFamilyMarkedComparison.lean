import RequestProject.Vasiu.OriginalPrescribedStageFamilyBaseChangeMarkings

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The unexchanged actual original-stage comparison, packaged without
introducing any swapped-family or original-ground algebra conversion. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AbelianSchemeCore
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

theorem originalStageFamilyBaseChangeIso_marked :
    OriginalMarkedCarrierComparison (originalStageMarkedFamily R E).family
      ((originalStageMarkedFamily R D).baseChange
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom).family
      (originalStageMarkedFamily R E).first (originalStageMarkedFamily R E).second
      ((originalStageMarkedFamily R D).baseChange
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom).first
      ((originalStageMarkedFamily R D).baseChange
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom).second
      (originalStageFamilyBaseChangeIso R hij hthree D E) :=
  ⟨originalStageFamilyBaseChangeIso_over R hij hthree D E,
    originalStageFamilyBaseChangeIso_origin R hij hthree D E,
    originalStageFamilyBaseChangeIso_first R hij hthree D E,
    originalStageFamilyBaseChangeIso_second R hij hthree D E⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageFamilyBaseChangeIso_marked
