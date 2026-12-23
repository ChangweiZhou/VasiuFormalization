import RequestProject.Vasiu.OriginalPrescribedPointEqualityReceiver
import RequestProject.Vasiu.OriginalScalarPaddedMatrixPrefixOuterReadbacks
import RequestProject.Vasiu.OriginalScalarPaddedOuterMatrixNormalization
import RequestProject.Vasiu.CyclicMiddleMatrixEqualInputOuterReadbacks
import RequestProject.Vasiu.NativeScalarPaddedOuterPrescribedPoint

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Identification of the actual original finite word with
the native scalar-padded outer prescribed point, on the actual original upper
curve. All bases and target divisibility are produced; only the genuine
source and target matrix compatibilities are assumed. -/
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
local instance outerActualTargetLevel : NeZero i.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) i.two_le)⟩
local instance outerActualUpperLevel : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
local instance outerActualGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance outerActualGroundH : Algebra R H.carrier := outgoingSourceGroundAlgebra R H
local instance outerActualGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
local instance outerActualGroundTgt : Algebra R Tgt.carrier := outgoingSourceGroundAlgebra R Tgt
local instance outerActualNoethD : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance outerActualNoethH : IsNoetherianRing H.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R H
local instance outerActualNoethE : IsNoetherianRing E.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R E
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


local notation "M" => L*(b*b)
local notation "Pnum" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq (Eq.symm hJM)) (ZMod M)) PJ
local notation "APnum" => CommGroupSchemeOver.matrixFirstSection GW (𝟙 _) AH BH (Units.val Pnum)
local notation "BPnum" => CommGroupSchemeOver.matrixSecondSection GW (𝟙 _) AH BH (Units.val Pnum)
local notation "A0num" => nativeScalarPaddedReducedSection WH b APnum
local notation "B0num" => nativeScalarPaddedReducedSection WH b BPnum

include hl hj in
 theorem originalScalarPaddedOuterActual_upperBasis :
    (GW).IsDrinfeldBasisOver M (𝟙 _) AH BH := by
  simpa only [hj, hl] using! (originalStageNative_isDrinfeldBasis R H)
local notation "hAB" => originalScalarPaddedOuterActual_upperBasis R H e d N b hl hj
local notation "hbPnum" => nativeFullBasis_matrix_basis WH M
  (nativeScalarPadded_upper_bound e d N b he) AH BH hAB Pnum
local notation "hb0num" => nativeScalarPadded_reduced_basis WH L b hL huUpper APnum BPnum hbPnum
local notation "hu0" => nativeScalarPadded_level_unit (R:=H.carrier) L b huUpper
local notation "Jnum" => cyclicMiddleMatrixSecondFamily R WH e d N he hd hu0 A0num B0num hb0num CN

include hi in
 theorem originalScalarPaddedOuterActual_target_dvd : i.val∣M := by
  rw [hi]
  refine ⟨e*d*(b*b), ?_⟩
  ring
local notation "hiM" => originalScalarPaddedOuterActual_target_dvd R e d N b hi
variable (Qfull : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N))*(b*b))))
variable (hredQi : Matrix.GeneralLinearGroup.map (ZMod.castHom
  (originalScalarPaddedOuterActual_target_dvd R e d N b hi) (ZMod i.val)) Qfull=Qi)
local notation "Qfull3" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_trans hthreeI hiM) (ZMod 3)) Qfull
local notation "JnumQ" => OriginalMarkedFamily.matrix Jnum Qfull3

include hP hredQi in
 theorem originalScalarPaddedOuterActualPoint :
    fullWord = nativeScalarPaddedOuterPrescribedPoint R WH e d N b he hd huUpper AH BH hAB CN Pnum Qfull hi Tgt := by
  letI : NeZero i.val := ⟨by have := i.two_le; omega⟩
  have hAP := originalScalarPaddedOuterMatrix_source_first R H M hJM PJ
  have hBP := originalScalarPaddedOuterMatrix_source_second R H M hJM PJ
  have hA0 : A0num=A0 := congrArg (nativeScalarPaddedReducedSection WH b) hAP
  have hB0 : B0num=B0 := congrArg (nativeScalarPaddedReducedSection WH b) hBP
  have hnormC := cyclicMiddleMatrixEqualInputOuter_classifier R WH e d N he hd hu0
    A0num B0num A0 B0 hb0num hb0 hA0 hB0 CN hiM Qfull Qi hredQi hthreeI
  have hnormU := cyclicMiddleMatrixEqualInputOuter_projected_first R WH e d N he hd hu0
    A0num B0num A0 B0 hb0num hb0 hA0 hB0 CN hi hiM Qfull Qi hredQi hthreeI
  have hnormV := cyclicMiddleMatrixEqualInputOuter_projected_second R WH e d N he hd hu0
    A0num B0num A0 B0 hb0num hb0 hA0 hB0 CN hi hiM Qfull Qi hredQi hthreeI
  have hactualC := originalScalarPaddedMatrixPrefixOuter_coefficient R hlj hthreeL D H E Tgt P PJ hP e d N b he hd hl hj hk hi hthreeK C hthreeI Qi
  have hactualU := originalScalarPaddedMatrixPrefixOuter_first R hlj hthreeL D H E Tgt P PJ hP e d N b he hd hl hj hk hi hthreeK C hthreeI Qi
  have hactualV := originalScalarPaddedMatrixPrefixOuter_second R hlj hthreeL D H E Tgt P PJ hP e d N b he hd hl hj hk hi hthreeK C hthreeI Qi
  have hnative := nativeScalarPaddedOuterPrescribedPoint_spec R WH e d N b he hd huUpper AH BH hAB CN Pnum Qfull hi Tgt
  have hnormSpec := congrArg (fun f => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))) hnormC
  apply Tgt.points_ext_of_coefficientMap (classifierAlgHom R (JnumQ)).toRingHom
  · exact hactualC.trans hnormSpec.symm
  · exact hnative.1
  · exact hactualU.trans (hnormU.symm.trans hnative.2.1.symm)
  · exact hactualV.trans (hnormV.symm.trans hnative.2.2.symm)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedOuterActual_upperBasis
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedOuterActual_target_dvd
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedOuterActualPoint
