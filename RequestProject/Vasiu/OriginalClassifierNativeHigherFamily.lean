import RequestProject.Vasiu.OriginalMarkedClassifierNativeSections
import RequestProject.Vasiu.NativeCyclicHigherMarkedFamilyData

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Higher quotient at the EXACT classifier-native curve of an arbitrary
marked family, retaining the supplied actual higher sections. This boundary
contains no change-of-equation transport. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open WeierstrassCubic
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [IsNoetherianRing T] [Algebra R0 T]
variable (M : OriginalMarkedFamily T)
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*N) : ℕ) : T))
variable (U V : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) M.family.hom)
variable (hb : M.family.toCommGroupSchemeOver.IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) U V)

include hb in
theorem classifierNativeHigher_basis :
    (projectiveCommGroupScheme (classifierNativeCurve R0 M)).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _)
      (classifierNativeSection R0 M U) (classifierNativeSection R0 M V) :=
  (classifierNativeSection_basis_iff R0 M _ U V).mpr hb

def classifierNativeHigherFamily : OriginalMarkedFamily T :=
  nativeCyclicHigherMarkedFamily (classifierNativeCurve R0 M) d N hd hu
    (classifierNativeSection R0 M U) (classifierNativeSection R0 M V)
    (classifierNativeHigher_basis R0 M d N U V hb)

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierNativeHigherFamily
