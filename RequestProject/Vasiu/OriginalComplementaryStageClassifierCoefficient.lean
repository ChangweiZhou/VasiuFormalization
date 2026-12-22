import RequestProject.Vasiu.OriginalComplementaryStageReturnMarkedComparison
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
local instance originalComplementaryStageClassifierCoefficientNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance originalComplementaryStageClassifierCoefficientGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d) (hj : j.val=d*(3*(d*N)))

theorem originalComplementaryStage_classifier :
    Spec.map (CommRingCat.ofHom (OriginalMarkedFamily.classifierAlgHom R
      (originalComplementaryStageFinalFamily R D d N hd hj)).toRingHom) = D.baseMap := by
  have hc := (OriginalMarkedFamily.classifierAlgHom_eq_iff R
    (originalComplementaryStageFinalFamily R D d N hd hj) (originalStageMarkedFamily R D)).2
    ⟨originalComplementaryStageReturnIso R D d N hd hj,
      originalComplementaryStageReturnIso_marked R D d N hd hj⟩
  rw [hc,originalStageMarkedFamily_classifier]
  exact D.baseMap_eq_spec.symm


end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStage_classifier
