import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeCyclicInput
import RequestProject.Vasiu.NativeCyclicHigherPrescribedPoint

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A genuine outgoing finite-level morphism from the SAME original prescribed
stage. Its coefficient point is the classifier of the constructed cyclic
quotient, not the original coefficient point or the natural forgetful map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {i j : UnitDrinfeldLevel R}
variable (D : OriginalPrescribedDrinfeldAlgebra R j)
variable (E : OriginalPrescribedDrinfeldAlgebra R i)
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hj : j.val = d*(3*N)) (hi : i.val = 3*N)

include hi in
theorem originalPrescribedDrinfeld_exists_cyclicOutgoingPoint :
    letI : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R D
    letI : Algebra R D.carrier :=
      ((algebraMap (CoordinateRing R) D.carrier).comp (algebraMap R (CoordinateRing R))).toAlgebra
    let W := originalStageNativeCurve R D
    let A := originalStageNativeFirst R D
    let B := originalStageNativeSecond R D
    let hu := originalStageNative_cyclicUpper_isUnit R D d N hj
    let hb := originalStageNative_cyclicUpper_basis R D d N hj
    let M := nativeCyclicHigherMarkedFamily W d N hd hu A B hb
    let U := nativeCyclicHigherMarkedFirst W d N hd hu A B hb
    let V := nativeCyclicHigherMarkedSecond W d N hd hu A B hb
    ∃ l : Spec (CommRingCat.of D.carrier) ⟶ Spec (CommRingCat.of E.carrier),
      l ≫ E.baseMap = Spec.map (CommRingCat.ofHom
        (OriginalMarkedFamily.classifierAlgHom R M).toRingHom) ∧
      l ≫ E.first.val = (OriginalMarkedFamily.classifierProjectedSection R M U).val ∧
      l ≫ E.second.val = (OriginalMarkedFamily.classifierProjectedSection R M V).val := by
  letI : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R D
  letI : Algebra R D.carrier :=
    ((algebraMap (CoordinateRing R) D.carrier).comp (algebraMap R (CoordinateRing R))).toAlgebra
  dsimp only
  exact nativeCyclicHigher_exists_prescribedPoint R
    (originalStageNativeCurve R D) d N hd
    (originalStageNative_cyclicUpper_isUnit R D d N hj)
    (originalStageNativeFirst R D) (originalStageNativeSecond R D)
    (originalStageNative_cyclicUpper_basis R D d N hj) hi E

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeld_exists_cyclicOutgoingPoint
