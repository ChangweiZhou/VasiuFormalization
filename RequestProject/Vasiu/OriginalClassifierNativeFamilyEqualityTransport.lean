import RequestProject.Vasiu.OriginalMarkedClassifierNativeSections
import RequestProject.Vasiu.NativeCubicCurveIdentityBasisTransport

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A literal marked-family equality transports its actual classifier-native
sections, before specialization to large chosen finite-stage families. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open WeierstrassCubic
variable (R0 : Type) [CommRing R0] {R : Type} [CommRing R] [Algebra R0 R]
theorem classifierNativeSection_family_eq
    (M L : OriginalMarkedFamily R) (h : M=L)
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) M.family.hom)
    (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) L.family.hom)
    (hPQ : HEq P Q) :
    nativeCurveIdentitySectionEquiv (classifierNativeCurve R0 M) (classifierNativeCurve R0 L)
      (congrArg (classifierNativeCurve R0) h) (classifierNativeSection R0 M P) =
      classifierNativeSection R0 L Q := by
  cases h
  cases hPQ
  rfl
end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierNativeSection_family_eq
