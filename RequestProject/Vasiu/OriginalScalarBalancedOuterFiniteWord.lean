import RequestProject.Vasiu.OriginalScalarPaddedOuterActualPoint
import RequestProject.Vasiu.OriginalScalarBalancedMiddleFiniteWord
import RequestProject.Vasiu.NativeScalarPaddedOuterWeightedPrescribedPoint

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Equality of actual outer-marked original finite words
on one unchanged original upper stage, from scalar balance and the genuine
weighted full-matrix identity. No additional geometric premises are supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {l l' j k k' i : UnitDrinfeldLevel R}
variable (D : OriginalPrescribedDrinfeldAlgebra R l)
variable (D' : OriginalPrescribedDrinfeldAlgebra R l')
variable (H : OriginalPrescribedDrinfeldAlgebra R j)
variable (E : OriginalPrescribedDrinfeldAlgebra R k)
variable (E' : OriginalPrescribedDrinfeldAlgebra R k')
variable (Tgt : OriginalPrescribedDrinfeldAlgebra R i)
local instance balancedOuterNoethH : IsNoetherianRing H.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R H
local instance balancedOuterGroundH : Algebra R H.carrier := outgoingSourceGroundAlgebra R H
local instance balancedOuterGroundTgt : Algebra R Tgt.carrier := outgoingSourceGroundAlgebra R Tgt
local instance balancedOuterUpperLevel : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
local instance balancedOuterTargetLevel : NeZero i.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) i.two_le)⟩
variable (e d b e' d' b' N : ℕ)
variable [NeZero e] [NeZero d] [NeZero b] [NeZero e'] [NeZero d'] [NeZero b'] [NeZero N]
variable (he : 2≤e) (hd : 2≤d) (hb : 2≤b)
variable (he' : 2≤e') (hd' : 2≤d') (hb' : 2≤b')
variable (hl : l.val=e*(3*(d*N))) (hl' : l'.val=e'*(3*(d'*N)))
variable (hj : j.val=l.val*(b*b)) (h : b*b*(e*d)=b'*b'*(e'*d'))
variable (hk : k.val=3*(d*N)) (hk' : k'.val=3*(d'*N)) (hi : i.val=3*N)
variable (hthreeK : 3∣k.val) (hthreeK' : 3∣k'.val) (hthreeI : 3∣i.val)
local notation "hj2" => originalScalarBalancedMiddle_upper_eq R e d b e' d' b' N hl hl' hj h
local notation "hlj" => originalScalarBalancedMiddle_le R b hj
local notation "hlj2" => originalScalarBalancedMiddle_le R b' hj2
local notation "h3L" => originalScalarBalancedMiddle_three R e d N hl
local notation "h3L2" => originalScalarBalancedMiddle_three R e' d' N hl'
local notation "hJM" => Eq.trans hj (congrArg (fun x => x*(b*b)) hl)
local notation "hJM2" => Eq.trans hj2 (congrArg (fun x => x*(b'*b')) hl')
variable (P : Matrix.GeneralLinearGroup (Fin 2) (ZMod l.val))
variable (P' : Matrix.GeneralLinearGroup (Fin 2) (ZMod l'.val))
variable (PJ PJ' : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
variable (hP : Matrix.GeneralLinearGroup.map (ZMod.castHom (originalScalarBalancedMiddle_le R b hj) (ZMod l.val)) PJ=P)
variable (hP' : Matrix.GeneralLinearGroup.map (ZMod.castHom (originalScalarBalancedMiddle_le R b' (originalScalarBalancedMiddle_upper_eq R e d b e' d' b' N hl hl' hj h)) (ZMod l'.val)) PJ'=P')
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod k.val))
variable (C' : Matrix.GeneralLinearGroup (Fin 2) (ZMod k'.val))
local notation "CN" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq (Eq.symm hk)) (ZMod (3*(d*N)))) C
local notation "CN2" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq (Eq.symm hk')) (ZMod (3*(d'*N)))) C'
local notation "Pnum" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq (Eq.symm hJM)) (ZMod (e*(3*(d*N))*(b*b)))) PJ
local notation "Pnum2" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq (Eq.symm hJM2)) (ZMod (e'*(3*(d'*N))*(b'*b')))) PJ'
variable (F : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N))*(b*b))))
variable (F' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e'*(3*(d'*N))*(b'*b'))))
variable (hred : F.val.map (ZMod.castHom
  (dvd_mul_of_dvd_left (dvd_mul_left (3*(d*N)) e) (b*b)) (ZMod (3*(d*N)))) =
    (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq (Eq.symm hk)) (ZMod (3*(d*N)))) C).val)
variable (hred' : F'.val.map (ZMod.castHom
  (dvd_mul_of_dvd_left (dvd_mul_left (3*(d'*N)) e') (b'*b')) (ZMod (3*(d'*N)))) =
    (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq (Eq.symm hk')) (ZMod (3*(d'*N)))) C').val)
variable (Qi Qi' : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val))
variable (Qfull : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N))*(b*b))))
variable (Qfull' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e'*(3*(d'*N))*(b'*b'))))
local notation "hiM" => originalScalarPaddedOuterActual_target_dvd R e d N b hi
local notation "hiM2" => originalScalarPaddedOuterActual_target_dvd R e' d' N b' hi
variable (hredQi : Matrix.GeneralLinearGroup.map (ZMod.castHom (originalScalarPaddedOuterActual_target_dvd R e d N b hi) (ZMod i.val)) Qfull=Qi)
variable (hredQi' : Matrix.GeneralLinearGroup.map (ZMod.castHom (originalScalarPaddedOuterActual_target_dvd R e' d' N b' hi) (ZMod i.val)) Qfull'=Qi')
variable (hW : ((b:ZMod (e*(3*(d*N))*(b*b))) •
    (Units.val (Matrix.GeneralLinearGroup.map
      (ZMod.castHom (dvd_of_eq (Eq.symm (Eq.trans hj (congrArg (fun x => x*(b*b)) hl))))
        (ZMod (e*(3*(d*N))*(b*b)))) PJ) *
      weightedDiagonalTwo e * F.val * weightedDiagonalTwo d * Qfull.val)).map
    (ZMod.castHom (dvd_of_eq (Eq.symm (scalarPaddedMiddle_level_eq (N:=N) h)))
      (ZMod (e'*(3*(d'*N))*(b'*b')))) =
    (b':ZMod (e'*(3*(d'*N))*(b'*b'))) •
      (Units.val (Matrix.GeneralLinearGroup.map
        (ZMod.castHom (dvd_of_eq (Eq.symm (Eq.trans
          (originalScalarBalancedMiddle_upper_eq R e d b e' d' b' N hl hl' hj h)
          (congrArg (fun x => x*(b'*b')) hl'))))
          (ZMod (e'*(3*(d'*N))*(b'*b')))) PJ') *
        weightedDiagonalTwo e' * F'.val * weightedDiagonalTwo d' * Qfull'.val))
local notation "W" => originalStageNativeCurve R H
local notation "A" => originalStageNativeFirst R H
local notation "B" => originalStageNativeSecond R H
local notation "hu" => originalScalarPaddedMatrixPrefixNative_upper_unit R H b (e*(3*(d*N))) hJM
local notation "hAB" => originalScalarPaddedOuterActual_upperBasis R H e d N b hl hj
local notation "gamma" => originalScalarPaddedMatrixPrefixMiddleAlgebra R hlj h3L D H E Tgt P e d N he hd hl hk hi hthreeK C
local notation "gamma2" => originalScalarPaddedMatrixPrefixMiddleAlgebra R hlj2 h3L2 D' H E' Tgt P' e' d' N he' hd' hl' hk' hi hthreeK' C'

include hb hb' hP hP' hred hred' hredQi hredQi' hW in
 theorem originalScalarBalancedOuter_finiteWord_eq :
    (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom gamma)) ≫ originalStageMatrixMap R Tgt hthreeI Qi) =
      (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom gamma2)) ≫ originalStageMatrixMap R Tgt hthreeI Qi') := by
  have hleft := originalScalarPaddedOuterActualPoint R hlj h3L D H E Tgt P PJ hP
    e d N b he hd hl hj hk hi hthreeK C hthreeI Qi Qfull hredQi
  have hright := originalScalarPaddedOuterActualPoint R hlj2 h3L2 D' H E' Tgt P' PJ' hP'
    e' d' N b' he' hd' hl' hj2 hk' hi hthreeK' C' hthreeI Qi' Qfull' hredQi'
  have hnative := nativeScalarPaddedOuterWeighted_prescribedPoint_eq R W e d b e' d' b' N
    he hd hb he' hd' hb' h hu A B hAB CN CN2 Pnum Pnum2 F F' hred hred' Qfull Qfull' hW hi Tgt
  exact hleft.trans (hnative.trans hright.symm)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarBalancedOuter_finiteWord_eq
