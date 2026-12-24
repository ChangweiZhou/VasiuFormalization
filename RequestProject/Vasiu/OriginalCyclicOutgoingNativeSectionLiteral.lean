import RequestProject.Vasiu.OriginalCyclicOutgoingNativeInput
import RequestProject.Vasiu.OriginalClassifierPointNativeSectionLiteral

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Bare literal coefficient transport at an actual outgoing point. No
nested-family alias appears in this declaration. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {j k : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R j)
-- Dec 2 Mathlib: reuse the ground instances of `OriginalCyclicOutgoingNativeInput` itself, so the
-- kernel compares identical instance constants.
attribute [local instance] outgoingNativeGroundD
variable (e L : ℕ) [NeZero e] [NeZero L] (he : 2 ≤ e)
variable (hj : j.val=e*(3*L)) (E : OriginalPrescribedDrinfeldAlgebra R k) (hk : k.val=3*L)
attribute [local instance] outgoingNativeGroundE
local notation "α" => AlgHom.toRingHom (originalCyclicOutgoingAlgebra R D e L he hj E hk)

theorem originalCyclicOutgoingNativeSection_literal
    (P : SchemeHomOver E.baseMap (universalAbelianScheme R).hom) :
    nativeCurveIdentitySectionEquiv ((originalStageNativeCurve R E).map α)
      (classifierNativeCurve R (originalCyclicOutgoingFamily R D e L he hj))
      (originalCyclicOutgoing_nativeCurve R D e L he hj E hk)
      (cyclicCoefficientSection (originalStageNativeCurve R E) α (originalStageNativeSection R E P)) =
    originalCyclicOutgoingNativeSection R D e L he hj E hk P :=
  classifierPointNativeCoefficientSection_literal R E
    (originalCyclicOutgoingFamily R D e L he hj) α
    (originalCyclicOutgoing_nativeCoefficient R D e L he hj E hk)
    (originalCyclicOutgoing_nativeCurve R D e L he hj E hk) P

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingNativeSection_literal
