import RequestProject.Vasiu.OriginalPrescribedDrinfeldCyclicOutgoingMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Opaque names for the literal nested kernel data already used to define
the original outgoing marked family. No alternative quotient is chosen. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
  (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d) (hi : i.val = d*(3*N))

local notation "W" => originalStageNativeCurve R D
local notation "G" => projectiveCommGroupScheme W

def originalCyclicKernelFirst : SchemeHomOver (𝟙 (Spec (CommRingCat.of D.carrier))) (G).hom :=
  (G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3
    ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N (originalStageNativeFirst R D))
def originalCyclicKernelSecond : SchemeHomOver (𝟙 (Spec (CommRingCat.of D.carrier))) (G).hom :=
  (G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3
    ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N (originalStageNativeSecond R D))

include hi in
theorem originalCyclicKernelUnit : IsUnit (d : D.carrier) :=
  nativeCyclicUpperDegreeUnit d 3 (nativeCyclicUpperThreeDegreeUnit d N
    (originalStageNative_cyclicUpper_isUnit R D d N hi))

include hd hi in
theorem originalCyclicKernelBasis :
    (G).IsDrinfeldBasisOver d (𝟙 _)
      (originalCyclicKernelFirst R D N) (originalCyclicKernelSecond R D N) :=
  nativeCyclicUpperBasis_lower W d 3 hd
    (nativeCyclicUpperThreeDegreeUnit d N (originalStageNative_cyclicUpper_isUnit R D d N hi))
    ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N (originalStageNativeFirst R D))
    ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N (originalStageNativeSecond R D))
    (nativeCyclicUpperBasis_lowerThreeDegree W d N hd
      (originalStageNative_cyclicUpper_isUnit R D d N hi)
      (originalStageNativeFirst R D) (originalStageNativeSecond R D)
      (originalStageNative_cyclicUpper_basis R D d N hi))

variable [IsNoetherianRing R]
local instance cyclicKernelDataNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D

theorem originalCyclicOutgoingFamily_nativeGroup :
    (originalCyclicOutgoingFamily R D d N hd hi).family.toCommGroupSchemeOver =
    nativeCyclicQuotientCommGroup W d (originalCyclicKernelUnit R D d N hi)
      (originalCyclicKernelFirst R D N) (originalCyclicKernelSecond R D N) hd
      (originalCyclicKernelBasis R D d N hd hi) := rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicKernelBasis
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingFamily_nativeGroup
