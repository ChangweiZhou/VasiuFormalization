import RequestProject.Vasiu.OriginalComplementaryStageReturnMarkings
import RequestProject.Vasiu.OriginalPrescribedStageClassifierReadbacks

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual complementary final family classifies to the literal old
coefficient point. Both higher projected sections are the original d²
multiples; no classifier or scalar compatibility is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open WeierstrassCubic AbelianSchemeCore
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  {j : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R j)
local instance originalComplementaryStageReturnMarkedComparisonNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance originalComplementaryStageReturnMarkedComparisonGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d) (hj : j.val=d*(3*(d*N)))

theorem originalComplementaryStageReturnIso_marked :
    OriginalMarkedCarrierComparison (originalComplementaryStageFinalFamily R D d N hd hj).family
      (originalStageMarkedFamily R D).family
      (originalComplementaryStageFinalFamily R D d N hd hj).first
      (originalComplementaryStageFinalFamily R D d N hd hj).second
      (originalStageMarkedFamily R D).first (originalStageMarkedFamily R D).second
      (originalComplementaryStageReturnIso R D d N hd hj) :=
  ⟨originalComplementaryStageReturnIso_over R D d N hd hj,
    originalComplementaryStageReturnIso_origin R D d N hd hj,
    originalComplementaryStageReturnIso_first R D d N hd hj,
    originalComplementaryStageReturnIso_second R D d N hd hj⟩


end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStageReturnIso_marked
