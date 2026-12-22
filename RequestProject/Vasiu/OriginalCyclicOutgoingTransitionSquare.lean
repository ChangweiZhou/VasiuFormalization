import RequestProject.Vasiu.OriginalCyclicOutgoingHigherComparison
import RequestProject.Vasiu.OriginalMarkedClassifierVaryingSourceSquare
import RequestProject.Vasiu.CyclicOriginalStageIndexArithmetic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual original finite-stage outgoing square. Source coefficient,
quotient, full-three, higher marking, and classifier compatibilities are all
produced; none is an extra hypothesis. The maps change the coefficient point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  {a b i j : UnitDrinfeldLevel R} (hab : a ≤ b) (hthreeA : 3 ∣ a.val)
  (D : OriginalPrescribedDrinfeldAlgebra R a) (E : OriginalPrescribedDrinfeldAlgebra R b)
  (F : OriginalPrescribedDrinfeldAlgebra R i) (H : OriginalPrescribedDrinfeldAlgebra R j)
  (d N M : ℕ) [NeZero d] [NeZero N] [NeZero M]
  (hd : 2 ≤ d) (ha : a.val = d*(3*N)) (hb : b.val = d*(3*M))
  (hi : i.val = 3*N) (hj : j.val = 3*M) (hij : i ≤ j) (hthreeI : 3 ∣ i.val)
local instance : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance : IsNoetherianRing E.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance : Algebra R E.carrier := outgoingSourceGroundAlgebra R E

theorem originalCyclicOutgoingMap_transition_square :
    originalCyclicOutgoingMap R E d M hd hb H hj ≫
      originalPrescribedDrinfeldTransitionMap R hij hthreeI F H =
    originalPrescribedDrinfeldTransitionMap R hab hthreeA D E ≫
      originalCyclicOutgoingMap R D d N hd ha F hi := by
  let MD := originalCyclicOutgoingFamily R D d N hd ha
  let ME := originalCyclicOutgoingFamily R E d M hd hb
  let phi := originalCyclicOutgoingGroundTransition R hab hthreeA D E
  have hratio : j.val/i.val = b.val/a.val := by
    apply Nat.eq_of_mul_eq_mul_right (lt_of_lt_of_le (by decide : 0 < 2) i.two_le)
    rw [Nat.div_mul_cancel hij]
    have h := cyclicOriginalStage_quotient_mul_three a.val b.val d N M
      (lt_of_lt_of_le (by decide : 0 < 2) hd) hab ha hb
    simpa only [hi,hj] using! h.symm
  rw [← originalCyclicOutgoingGroundTransition_spec R hab hthreeA D E]
  apply OriginalMarkedFamily.classifierPrescribedPoint_varyingSource_square R MD ME phi
    (originalCyclicOutgoingMarkedCarrierIso R hab hthreeA D E d N M hd ha hb)
    (originalCyclicOutgoingMarkedCarrierIso_spec R hab hthreeA D E d N M hd ha hb)
    hij hthreeI F H
    (originalCyclicOutgoingFirst R D d N hd ha) (originalCyclicOutgoingSecond R D d N hd ha)
    (originalCyclicOutgoingFirst R E d M hd hb) (originalCyclicOutgoingSecond R E d M hd hb)
  · rw [hratio]
    exact originalCyclicOutgoingCoefficient_higherFirst R hab hthreeA D E d N M hd ha hb
  · rw [hratio]
    exact originalCyclicOutgoingCoefficient_higherSecond R hab hthreeA D E d N M hd ha hb
  · exact (originalCyclicOutgoingMap_spec R D d N hd ha F hi).1
  · exact (originalCyclicOutgoingMap_spec R E d M hd hb H hj).1
  · exact (originalCyclicOutgoingMap_spec R D d N hd ha F hi).2.1
  · exact (originalCyclicOutgoingMap_spec R D d N hd ha F hi).2.2
  · exact (originalCyclicOutgoingMap_spec R E d M hd hb H hj).2.1
  · exact (originalCyclicOutgoingMap_spec R E d M hd hb H hj).2.2

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicOutgoingMap_transition_square
