import RequestProject.Vasiu.OriginalScalarPaddedMatrixPrefixMiddleBridge
import RequestProject.Vasiu.OriginalClassifierPointMatrixCoefficient
import RequestProject.Vasiu.OriginalClassifierPointMatrixReadbacks

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual final right-matrix readbacks for the scalar-padded
original word. The target family is genuinely re-marked by Q_i modulo 3,
and both projected labels are the Q_i columns at the actual target level.
No full-upper-modulus matrix normalization is asserted here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {l j k i : UnitDrinfeldLevel R} (hlj : l≤j) (hthreeL : 3∣l.val)
variable (D : OriginalPrescribedDrinfeldAlgebra R l)
variable (H : OriginalPrescribedDrinfeldAlgebra R j)
variable (E : OriginalPrescribedDrinfeldAlgebra R k)
variable (Tgt : OriginalPrescribedDrinfeldAlgebra R i)
local instance prefixOuterTargetLevel : NeZero i.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) i.two_le)⟩
local instance prefixOuterUpperLevel : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
local instance prefixOuterGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance prefixOuterGroundH : Algebra R H.carrier := outgoingSourceGroundAlgebra R H
local instance prefixOuterGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
local instance prefixOuterGroundTgt : Algebra R Tgt.carrier := outgoingSourceGroundAlgebra R Tgt
local instance prefixOuterNoethD : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance prefixOuterNoethH : IsNoetherianRing H.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R H
local instance prefixOuterNoethE : IsNoetherianRing E.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R E
variable (P : Matrix.GeneralLinearGroup (Fin 2) (ZMod l.val))
variable (PJ : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
variable (hP : Matrix.GeneralLinearGroup.map (ZMod.castHom hlj (ZMod l.val)) PJ=P)
variable (e d N b : ℕ) [NeZero e] [NeZero d] [NeZero N] [NeZero b]
variable (he : 2≤e) (hd : 2≤d)
variable (hl : l.val=e*(3*(d*N))) (hj : j.val=l.val*(b*b))
variable (hk : k.val=3*(d*N)) (hi : i.val=3*N) (hthreeK : 3∣k.val)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod k.val))
local notation "L" => e*(3*(d*N))
local notation "hJM" => hj.trans (congrArg (fun x => x*(b*b)) hl)
local notation "hL" => nativeScalarPaddedMiddle_level_bound e d N he
local notation "MJ" => originalStageMatrixMarkedFamily R H (hthreeL.trans hlj) PJ
local notation "UJ" => originalStageMatrixFirst R H PJ
local notation "VJ" => originalStageMatrixSecond R H PJ
local notation "GJ" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family MJ)
local notation "U0" => GoodReductionJacobian.RelativeGroupLaw.nsmul (CommGroupSchemeOver.toAnthropicRelativeGroupLaw GJ) (𝟙 _) (b*b) UJ
local notation "V0" => GoodReductionJacobian.RelativeGroupLaw.nsmul (CommGroupSchemeOver.toAnthropicRelativeGroupLaw GJ) (𝟙 _) (b*b) VJ
local notation "phi" => originalScalarPaddedMatrixPrefixAlgebra R hlj hthreeL D H P
local notation "hc" => originalScalarPaddedMatrixPrefix_coefficient R hlj hthreeL D H P PJ hP
local notation "hU" => originalScalarPaddedMatrixPrefix_first R hlj hthreeL D H P PJ hP b hj
local notation "hV" => originalScalarPaddedMatrixPrefix_second R hlj hthreeL D H P PJ hP b hj
local notation "hbM" => originalScalarPaddedMatrixPrefixNative_basis R H (hthreeL.trans hlj) PJ b L hL hJM
local notation "VN" => classifierNativeCurve R MJ
local notation "AN" => classifierNativeSection R MJ U0
local notation "BN" => classifierNativeSection R MJ V0
local notation "hbN" => Iff.mpr (classifierNativeSection_basis_iff R MJ L U0 V0) hbM
local notation "huD" => originalStageNative_cyclicUpper_isUnit R D e (d*N) hl
local notation "huN" => cyclicCoefficient_level_unit (AlgHom.toRingHom phi) L huD
local notation "WH" => originalStageNativeCurve R H
local notation "GW" => projectiveCommGroupScheme WH
local notation "AH" => originalStageNativeFirst R H
local notation "BH" => originalStageNativeSecond R H
local notation "AP" => CommGroupSchemeOver.matrixFirstSection GW (𝟙 _) AH BH (Units.val PJ)
local notation "BP" => CommGroupSchemeOver.matrixSecondSection GW (𝟙 _) AH BH (Units.val PJ)
local notation "A0" => nativeScalarPaddedReducedSection WH b AP
local notation "B0" => nativeScalarPaddedReducedSection WH b BP
local notation "huUpper" => originalScalarPaddedMatrixPrefixNative_upper_unit R H b L hJM
local notation "hbUpper" => originalScalarPaddedMatrixPrefixNative_upper_basis R H PJ b L hJM
local notation "hb0" => nativeScalarPadded_reduced_basis WH L b hL huUpper AP BP hbUpper
local notation "EJ" => originalStageMatrixNativeGroupIso R H (hthreeL.trans hlj) PJ
local notation "hA" => originalScalarPaddedMatrixPrefixNative_first R H (hthreeL.trans hlj) PJ b
local notation "hB" => originalScalarPaddedMatrixPrefixNative_second R H (hthreeL.trans hlj) PJ b
local notation "CN" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hk.symm) (ZMod (3*(d*N)))) C
local notation "JW" => cyclicMiddleMatrixSecondFamily R WH e d N he hd huN A0 B0 hb0 CN
local notation "JV" => cyclicMiddleMatrixSecondFamily R VN e d N he hd huN AN BN hbN CN
local notation "beta" => originalClassifierPointMiddleAlgebra R D E phi e d N he hl hk hthreeK C
local notation "hkU" => hk.trans (Nat.mul_left_comm 3 d N)
local notation "F0" => originalCyclicOutgoingFamily R E d N hd hkU


local notation "gamma" => originalScalarPaddedMatrixPrefixMiddleAlgebra R hlj hthreeL D H E Tgt P e d N he hd hl hk hi hthreeK C
local notation "UH" => cyclicMiddleMatrixHigherFirst R WH e d N he hd huN A0 B0 hb0 CN
local notation "VH" => cyclicMiddleMatrixHigherSecond R WH e d N he hd huN A0 B0 hb0 CN
variable (hthreeI : 3∣i.val)
variable (Qi : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val))
local notation "Qi3" => Matrix.GeneralLinearGroup.map (ZMod.castHom hthreeI (ZMod 3)) Qi
local notation "JQ" => OriginalMarkedFamily.matrix JW Qi3
local notation "Gout" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family JW)
local notation "UQ" => CommGroupSchemeOver.matrixFirstSection Gout (𝟙 _) UH VH Qi.val
local notation "VQ" => CommGroupSchemeOver.matrixSecondSection Gout (𝟙 _) UH VH Qi.val
local notation "fullWord" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom gamma)) ≫ originalStageMatrixMap R Tgt hthreeI Qi

include hP hj in
 theorem originalScalarPaddedMatrixPrefixOuter_coefficient :
    fullWord ≫ Tgt.baseMap =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R (JQ)).toRingHom) := by
  have hc0 := originalScalarPaddedMatrixPrefixMiddle_coefficient R hlj hthreeL D H E Tgt P PJ hP e d N b he hd hl hj hk hi hthreeK C
  have hcQ : Spec.map (CommRingCat.ofHom (classifierAlgHom R (JW)).toRingHom) =
      Spec.map (CommRingCat.ofHom (AlgHom.toRingHom gamma)) ≫ originalStageCoefficientMap R Tgt := by
    simpa only [Tgt.baseMap_eq_spec] using! hc0.symm
  exact classifierPoint_matrix_coefficient R Tgt (JW) gamma hcQ hthreeI Qi

include hP hj in
 theorem originalScalarPaddedMatrixPrefixOuter_first :
    fullWord ≫ Tgt.first.val = (classifierProjectedSection R (JQ) UQ).val := by
  have hc0 := originalScalarPaddedMatrixPrefixMiddle_coefficient R hlj hthreeL D H E Tgt P PJ hP e d N b he hd hl hj hk hi hthreeK C
  have hU0 := originalScalarPaddedMatrixPrefixMiddle_first R hlj hthreeL D H E Tgt P PJ hP e d N b he hd hl hj hk hi hthreeK C
  have hV0 := originalScalarPaddedMatrixPrefixMiddle_second R hlj hthreeL D H E Tgt P PJ hP e d N b he hd hl hj hk hi hthreeK C
  have hcQ : Spec.map (CommRingCat.ofHom (classifierAlgHom R (JW)).toRingHom) =
      Spec.map (CommRingCat.ofHom (AlgHom.toRingHom gamma)) ≫ originalStageCoefficientMap R Tgt := by
    simpa only [Tgt.baseMap_eq_spec] using! hc0.symm
  exact classifierPoint_matrix_first R Tgt (JW) gamma hcQ hthreeI Qi UH VH hU0.symm hV0.symm

include hP hj in
 theorem originalScalarPaddedMatrixPrefixOuter_second :
    fullWord ≫ Tgt.second.val = (classifierProjectedSection R (JQ) VQ).val := by
  have hc0 := originalScalarPaddedMatrixPrefixMiddle_coefficient R hlj hthreeL D H E Tgt P PJ hP e d N b he hd hl hj hk hi hthreeK C
  have hU0 := originalScalarPaddedMatrixPrefixMiddle_first R hlj hthreeL D H E Tgt P PJ hP e d N b he hd hl hj hk hi hthreeK C
  have hV0 := originalScalarPaddedMatrixPrefixMiddle_second R hlj hthreeL D H E Tgt P PJ hP e d N b he hd hl hj hk hi hthreeK C
  have hcQ : Spec.map (CommRingCat.ofHom (classifierAlgHom R (JW)).toRingHom) =
      Spec.map (CommRingCat.ofHom (AlgHom.toRingHom gamma)) ≫ originalStageCoefficientMap R Tgt := by
    simpa only [Tgt.baseMap_eq_spec] using! hc0.symm
  exact classifierPoint_matrix_second R Tgt (JW) gamma hcQ hthreeI Qi UH VH hU0.symm hV0.symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMatrixPrefixOuter_coefficient
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMatrixPrefixOuter_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMatrixPrefixOuter_second
