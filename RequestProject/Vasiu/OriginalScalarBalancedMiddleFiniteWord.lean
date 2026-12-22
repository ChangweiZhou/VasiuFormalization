import RequestProject.Vasiu.OriginalScalarPaddedMiddleFinitePoint
import RequestProject.Vasiu.NativeScalarPaddedWeightedPrescribedPoint

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual transition-prefixed original finite words, on one common
original source. Both lower sources are the original prescribed algebras. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {l l' j k k' i : UnitDrinfeldLevel R}
variable (D : OriginalPrescribedDrinfeldAlgebra R l) (D' : OriginalPrescribedDrinfeldAlgebra R l')
variable (H : OriginalPrescribedDrinfeldAlgebra R j)
variable (E : OriginalPrescribedDrinfeldAlgebra R k) (E' : OriginalPrescribedDrinfeldAlgebra R k')
local instance originalScalarBalancedMiddleFiniteWordToken1 : IsNoetherianRing H.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R H
local instance originalScalarBalancedMiddleFiniteWordToken2 : Algebra R H.carrier := outgoingSourceGroundAlgebra R H
variable (e d b e' d' b' N : ℕ)
variable [NeZero e] [NeZero d] [NeZero b] [NeZero e'] [NeZero d'] [NeZero b'] [NeZero N]
variable (he : 2≤e) (hd : 2≤d) (hb : 2≤b) (he' : 2≤e') (hd' : 2≤d') (hb' : 2≤b')
variable (hl : l.val=e*(3*(d*N))) (hl' : l'.val=e'*(3*(d'*N)))
variable (hj : j.val=l.val*(b*b)) (h : b*b*(e*d)=b'*b'*(e'*d'))
variable (hk : k.val=3*(d*N)) (hk' : k'.val=3*(d'*N))
variable (hthree : 3 ∣ k.val) (hthree' : 3 ∣ k'.val)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod k.val))
variable (C' : Matrix.GeneralLinearGroup (Fin 2) (ZMod k'.val))
local notation "CN" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hk.symm) (ZMod (3*(d*N)))) C
local notation "CN2" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hk'.symm) (ZMod (3*(d'*N)))) C'

include hl hl' hj h in
theorem originalScalarBalancedMiddle_upper_eq : j.val=l'.val*(b'*b') := by
  calc
    j.val = e*(3*(d*N))*(b*b) := by rw [hj,hl]
    _ = e'*(3*(d'*N))*(b'*b') := scalarPaddedMiddle_level_eq (N:=N) h
    _ = l'.val*(b'*b') := by rw [hl']
local notation "hj2" => originalScalarBalancedMiddle_upper_eq R e d b e' d' b' N hl hl' hj h
include hj in
theorem originalScalarBalancedMiddle_le : l ≤ j := by
  change l.val ∣ j.val
  rw [hj]
  exact dvd_mul_right _ _
include hl in
theorem originalScalarBalancedMiddle_three : 3 ∣ l.val := by
  rw [hl]
  exact dvd_mul_of_dvd_right (dvd_mul_right 3 (d*N)) e
local notation "hlj" => originalScalarBalancedMiddle_le R b hj
local notation "hlj2" => originalScalarBalancedMiddle_le R b' hj2
local notation "h3L" => originalScalarBalancedMiddle_three R e d N hl
local notation "h3L2" => originalScalarBalancedMiddle_three R e' d' N hl'
local notation "W" => originalStageNativeCurve R H
local notation "A" => originalStageNativeFirst R H
local notation "B" => originalStageNativeSecond R H
local notation "hu" => originalScalarPaddedMiddle_unit R H e d N b hl hj
local notation "hAB" => originalScalarPaddedMiddle_basis R H e d N b hl hj
variable (F : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N))*(b*b))))
variable (F' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e'*(3*(d'*N))*(b'*b'))))
variable (hred : F.val.map (ZMod.castHom
  (dvd_mul_of_dvd_left (dvd_mul_left (3*(d*N)) e) (b*b)) (ZMod (3*(d*N)))) = (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hk.symm) (ZMod (3*(d*N)))) C).val)
variable (hred' : F'.val.map (ZMod.castHom
  (dvd_mul_of_dvd_left (dvd_mul_left (3*(d'*N)) e') (b'*b')) (ZMod (3*(d'*N)))) = (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hk'.symm) (ZMod (3*(d'*N)))) C').val)
variable (hW : ((b:ZMod (e*(3*(d*N))*(b*b))) •
    (weightedDiagonalTwo e*F.val*weightedDiagonalTwo d)).map
  (ZMod.castHom (dvd_of_eq (Eq.symm (scalarPaddedMiddle_level_eq (N:=N) h)))
    (ZMod (e'*(3*(d'*N))*(b'*b')))) =
  (b':ZMod (e'*(3*(d'*N))*(b'*b'))) • (weightedDiagonalTwo e'*F'.val*weightedDiagonalTwo d'))
variable (Tgt : OriginalPrescribedDrinfeldAlgebra R i) (hi : i.val=3*N)

include hb hb' hred hred' hW in
theorem originalScalarBalancedMiddle_finiteWord_eq :
    (originalPrescribedDrinfeldTransitionMap R hlj h3L D H ≫
      (originalCyclicOutgoingMap R D e (d*N) he hl E hk ≫ originalStageMatrixMap R E hthree C)) ≫
        originalCyclicOutgoingMap R E d N hd (hk.trans (Nat.mul_left_comm 3 d N)) Tgt hi =
    (originalPrescribedDrinfeldTransitionMap R hlj2 h3L2 D' H ≫
      (originalCyclicOutgoingMap R D' e' (d'*N) he' hl' E' hk' ≫ originalStageMatrixMap R E' hthree' C')) ≫
        originalCyclicOutgoingMap R E' d' N hd' (hk'.trans (Nat.mul_left_comm 3 d' N)) Tgt hi := by
  have hp := nativeScalarPaddedWeighted_prescribedPoint_eq R W e d b e' d' b' N
    he hd hb he' hd' hb' h hu A B hAB CN CN2 F F' hred hred' hW hi Tgt
  exact (originalScalarPaddedMiddle_finitePoint R hlj h3L D H E e d N b he hd hl hj hk hthree C Tgt hi).trans
    (hp.trans (originalScalarPaddedMiddle_finitePoint R hlj2 h3L2 D' H E' e' d' N b' he' hd' hl' hj2 hk' hthree' C' Tgt hi).symm)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarBalancedMiddle_finiteWord_eq
