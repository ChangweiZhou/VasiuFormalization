import RequestProject.Vasiu.OriginalPrescribedDrinfeldAlgebraChoice
import RequestProject.Vasiu.StandardModularUniversalIsogenyInput

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Noetherianity of the actual original finite-level coefficient algebras.
Only the original ground is assumed Noetherian; the chosen finite refinement
and its literal coefficient scalar map are unchanged. No limit-ring claim. -/
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsNoetherianRing R]

theorem originalPrescribedDrinfeldAlgebra_isNoetherian
    {i : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R i) :
    IsNoetherianRing D.carrier := by
  letI := coordinateRing_isNoetherian R
  letI : Algebra.FiniteType (CoordinateRing R) D.carrier := inferInstance
  exact Algebra.FiniteType.isNoetherianRing (CoordinateRing R) D.carrier

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldAlgebra_isNoetherian
