import RequestProject.Vasiu.OriginalCyclicOutgoingSwapPoint
import RequestProject.Vasiu.OriginalClassifierPointNativeSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual source data for same-direction cyclic iteration: the original
finite stage pulled along Out is the NEW classifier-native source with the
original ordered first-quotient images. No swap or old coefficient linearity. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {i j : UnitDrinfeldLevel R}
variable (D : OriginalPrescribedDrinfeldAlgebra R j)
local instance outgoingNativeGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hj : j.val = d*(3*N))
variable (E : OriginalPrescribedDrinfeldAlgebra R i) (hi : i.val = 3*N)
local instance outgoingNativeGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E

theorem originalCyclicOutgoing_nativeCoefficient :
    Spec.map (CommRingCat.ofHom (originalCyclicOutgoingAlgebra R D d N hd hj E hi).toRingHom) ≫
      E.baseMap = Spec.map (CommRingCat.ofHom
        (classifierAlgHom R (originalCyclicOutgoingFamily R D d N hd hj)).toRingHom) := by
  rw [originalCyclicOutgoingAlgebra_spec]
  exact (originalCyclicOutgoingMap_spec R D d N hd hj E hi).1

theorem originalCyclicOutgoing_nativeCurve :
    (originalStageNativeCurve R E).map
      (originalCyclicOutgoingAlgebra R D d N hd hj E hi).toRingHom =
      classifierNativeCurve R (originalCyclicOutgoingFamily R D d N hd hj) :=
  classifierPoint_nativeCurve R E (originalCyclicOutgoingFamily R D d N hd hj)
    (originalCyclicOutgoingAlgebra R D d N hd hj E hi).toRingHom
    (originalCyclicOutgoing_nativeCoefficient R D d N hd hj E hi)

def originalCyclicOutgoingNativeSection
    (P : SchemeHomOver E.baseMap (universalAbelianScheme R).hom) :
    SchemeHomOver (𝟙 (Spec (.of D.carrier)))
      (projectiveCommGroupScheme
        (classifierNativeCurve R (originalCyclicOutgoingFamily R D d N hd hj))).hom :=
  classifierPointNativeCoefficientSection R E (originalCyclicOutgoingFamily R D d N hd hj)
    (originalCyclicOutgoingAlgebra R D d N hd hj E hi).toRingHom
    (originalCyclicOutgoing_nativeCoefficient R D d N hd hj E hi) P

theorem originalCyclicOutgoingNativeSection_first :
    originalCyclicOutgoingNativeSection R D d N hd hj E hi E.first =
      classifierNativeSection R (originalCyclicOutgoingFamily R D d N hd hj)
        (originalCyclicOutgoingFirst R D d N hd hj) := by
  apply classifierPointNativeCoefficientSection_eq
  rw [originalCyclicOutgoingAlgebra_spec]
  exact (originalCyclicOutgoingMap_spec R D d N hd hj E hi).2.1

theorem originalCyclicOutgoingNativeSection_second :
    originalCyclicOutgoingNativeSection R D d N hd hj E hi E.second =
      classifierNativeSection R (originalCyclicOutgoingFamily R D d N hd hj)
        (originalCyclicOutgoingSecond R D d N hd hj) := by
  apply classifierPointNativeCoefficientSection_eq
  rw [originalCyclicOutgoingAlgebra_spec]
  exact (originalCyclicOutgoingMap_spec R D d N hd hj E hi).2.2

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoing_nativeCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingNativeSection_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingNativeSection_second
