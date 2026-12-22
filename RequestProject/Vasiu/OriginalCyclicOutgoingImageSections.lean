import RequestProject.Vasiu.OriginalCyclicOutgoingKernelData
import RequestProject.Vasiu.NativeCubicCyclicQuotientCoefficientSections
import RequestProject.Vasiu.NativeCyclicDegreeImageReadback

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual named outgoing higher and full-three sections as images of literal
source sections on the SAME original quotient. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  {i : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R i)
  (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d) (hi : i.val = d*(3*N))
local instance outgoingImageNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local notation "W" => originalStageNativeCurve R D
local notation "G" => projectiveCommGroupScheme W
local notation "F" => originalCyclicOutgoingFamily R D d N hd hi

def originalCyclicOutgoingImage
    (A : SchemeHomOver (𝟙 (Spec (CommRingCat.of D.carrier))) (G).hom) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of D.carrier))) (F).family.hom :=
  nativeCyclicQuotientSectionImage W d (originalCyclicKernelUnit R D d N hi)
    (originalCyclicKernelFirst R D N) (originalCyclicKernelSecond R D N) hd
    (originalCyclicKernelBasis R D d N hd hi) A

theorem originalCyclicOutgoingFirst_as_image :
    originalCyclicOutgoingFirst R D d N hd hi =
      originalCyclicOutgoingImage R D d N hd hi (originalStageNativeFirst R D) := rfl

theorem originalCyclicOutgoingSecond_as_image :
    originalCyclicOutgoingSecond R D d N hd hi =
      originalCyclicOutgoingImage R D d N hd hi
        ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) d (originalStageNativeSecond R D)) :=
  (G).cyclicDegreeImageSecond_eq_first_nsmul (F).family.toCommGroupSchemeOver d
    (nativeCyclicHigherMarkedHom W d N hd
      (originalStageNative_cyclicUpper_isUnit R D d N hi)
      (originalStageNativeFirst R D) (originalStageNativeSecond R D)
      (originalStageNative_cyclicUpper_basis R D d N hi)) _

theorem originalCyclicOutgoingMarkedFirst_as_image :
    (F).first = originalCyclicOutgoingImage R D d N hd hi
      ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N (originalStageNativeFirst R D)) := rfl

theorem originalCyclicOutgoingMarkedSecond_as_image :
    (F).second = originalCyclicOutgoingImage R D d N hd hi
      ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) d
        ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N (originalStageNativeSecond R D))) :=
  (G).cyclicDegreeImageSecond_eq_first_nsmul (F).family.toCommGroupSchemeOver d
    (nativeCyclicHigherMarkedHom W d N hd
      (originalStageNative_cyclicUpper_isUnit R D d N hi)
      (originalStageNativeFirst R D) (originalStageNativeSecond R D)
      (originalStageNative_cyclicUpper_basis R D d N hi)) _

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingFirst_as_image
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingSecond_as_image
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingMarkedFirst_as_image
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingMarkedSecond_as_image
