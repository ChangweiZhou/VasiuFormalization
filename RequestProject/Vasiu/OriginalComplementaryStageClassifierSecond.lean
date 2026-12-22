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
local instance originalComplementaryStageClassifierSecondNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance originalComplementaryStageClassifierSecondGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d) (hj : j.val=d*(3*(d*N)))

theorem originalComplementaryStage_projected_second :
    (OriginalMarkedFamily.classifierProjectedSection R
      (originalComplementaryStageFinalFamily R D d N hd hj)
      (originalComplementaryStageHigherSecond R D d N hd hj)).val =
    ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      D.baseMap (d*d) D.second).val := by
  have h := OriginalMarkedFamily.classifierProjectedSection_markedIso R
    (originalComplementaryStageFinalFamily R D d N hd hj) (originalStageMarkedFamily R D)
    (originalComplementaryStageReturnIso R D d N hd hj)
    (originalComplementaryStageReturnIso_marked R D d N hd hj)
    (originalComplementaryStageHigherSecond R D d N hd hj) _
    (originalComplementaryStageReturnIso_higher_second R D d N hd hj)
  rw [OriginalMarkedFamily.classifierProjected_nsmul,
    CommGroupSchemeOver.native_nsmul_val,originalStageIntrinsicSection_classifierProjection] at h
  exact h.trans ((universalAbelianScheme R).toCommGroupSchemeOver.native_nsmul_val
    D.baseMap (d*d) D.second).symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStage_projected_second
