import RequestProject.Vasiu.OriginalCyclicOutgoingSwapPoint
import RequestProject.Vasiu.OriginalClassifierPointNativeSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual source data for the complementary quotient: the original finite
stage pulled along Out followed by S is the NEW classifier-native source,
with exactly the normalized exchanged first-quotient images. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {i j : UnitDrinfeldLevel R}
variable (D : OriginalPrescribedDrinfeldAlgebra R j)
local instance outgoingSwapNativeGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hj : j.val = d*(3*N))
variable (E : OriginalPrescribedDrinfeldAlgebra R i) (hi : i.val = 3*N)
local instance outgoingSwapNativeGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E

theorem originalCyclicOutgoingSwap_nativeCoefficient :
    Spec.map (CommRingCat.ofHom (originalCyclicOutgoingSwapAlgebra R D d N hd hj E hi).toRingHom) ≫
      E.baseMap = Spec.map (CommRingCat.ofHom
        (classifierAlgHom R (originalCyclicOutgoingFamily R D d N hd hj).swap).toRingHom) := by
  rw [originalCyclicOutgoingSwapAlgebra_spec]
  exact (originalCyclicOutgoingSwap_spec R D d N hd hj E hi).1

theorem originalCyclicOutgoingSwap_nativeCurve :
    (originalStageNativeCurve R E).map
      (originalCyclicOutgoingSwapAlgebra R D d N hd hj E hi).toRingHom =
      classifierNativeCurve R (originalCyclicOutgoingFamily R D d N hd hj).swap :=
  classifierPoint_nativeCurve R E (originalCyclicOutgoingFamily R D d N hd hj).swap
    (originalCyclicOutgoingSwapAlgebra R D d N hd hj E hi).toRingHom
    (originalCyclicOutgoingSwap_nativeCoefficient R D d N hd hj E hi)

def originalCyclicOutgoingSwapNativeSection
    (P : SchemeHomOver E.baseMap (universalAbelianScheme R).hom) :
    SchemeHomOver (𝟙 (Spec (.of D.carrier)))
      (projectiveCommGroupScheme
        (classifierNativeCurve R (originalCyclicOutgoingFamily R D d N hd hj).swap)).hom :=
  classifierPointNativeCoefficientSection R E (originalCyclicOutgoingFamily R D d N hd hj).swap
    (originalCyclicOutgoingSwapAlgebra R D d N hd hj E hi).toRingHom
    (originalCyclicOutgoingSwap_nativeCoefficient R D d N hd hj E hi) P

theorem originalCyclicOutgoingSwapNativeSection_first :
    originalCyclicOutgoingSwapNativeSection R D d N hd hj E hi E.first =
      classifierNativeSection R (originalCyclicOutgoingFamily R D d N hd hj).swap
        (originalCyclicOutgoingSecond R D d N hd hj) := by
  apply classifierPointNativeCoefficientSection_eq
  rw [originalCyclicOutgoingSwapAlgebra_spec]
  exact (originalCyclicOutgoingSwap_spec R D d N hd hj E hi).2.1

theorem originalCyclicOutgoingSwapNativeSection_second :
    originalCyclicOutgoingSwapNativeSection R D d N hd hj E hi E.second =
      classifierNativeSection R (originalCyclicOutgoingFamily R D d N hd hj).swap
        (originalCyclicOutgoingFirst R D d N hd hj) := by
  apply classifierPointNativeCoefficientSection_eq
  rw [originalCyclicOutgoingSwapAlgebra_spec]
  exact (originalCyclicOutgoingSwap_spec R D d N hd hj E hi).2.2

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingSwap_nativeCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingSwapNativeSection_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingSwapNativeSection_second
