import RequestProject.Vasiu.OriginalCyclicOutgoingImageSections
import RequestProject.Vasiu.CyclicDegreeTargetScalarReadbacks

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal scalar compatibility for the named outgoing source-image section
on the SAME actual quotient, before coefficient comparison is applied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  {i : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R i)
  (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d) (hi : i.val = d*(3*N))
local instance : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R D

theorem originalCyclicOutgoingImage_nsmul (k : ℕ)
    (A : SchemeHomOver (𝟙 (Spec (.of D.carrier)))
      (projectiveCommGroupScheme (originalStageNativeCurve R D)).hom) :
    (originalCyclicOutgoingFamily R D d N hd hi).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) k (originalCyclicOutgoingImage R D d N hd hi A) =
    originalCyclicOutgoingImage R D d N hd hi
      ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) k A) :=
  (projectiveCommGroupScheme (originalStageNativeCurve R D)).cyclicImageFirst_nsmul
    (originalCyclicOutgoingFamily R D d N hd hi).family.toCommGroupSchemeOver
    (nativeCyclicHigherMarkedHom (originalStageNativeCurve R D) d N hd
      (originalStageNative_cyclicUpper_isUnit R D d N hi)
      (originalStageNativeFirst R D) (originalStageNativeSecond R D)
      (originalStageNative_cyclicUpper_basis R D d N hi)) k A

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingImage_nsmul
