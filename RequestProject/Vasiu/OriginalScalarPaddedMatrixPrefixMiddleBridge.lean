import RequestProject.Vasiu.NativeCyclicMiddleMatrixSourceCarrierClassifier
import RequestProject.Vasiu.OriginalScalarPaddedMatrixPrefixSourceExists
import RequestProject.Vasiu.OriginalScalarPaddedMatrixPrefixInput
import RequestProject.Vasiu.OriginalScalarPaddedMatrixPrefixNativeBasis
import RequestProject.Vasiu.OriginalClassifierPointMiddleMatrixCoefficientClassifier
import RequestProject.Vasiu.NativeCyclicMiddleMatrixSourceIsoClassifier
import RequestProject.Vasiu.OriginalCyclicOutgoingSwapPoint

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Three readbacks for the actual original transition,
source matrix, outgoing e, middle matrix, and outgoing d. The comparison
uses the actual upper curve and its matrix-column reduced basis, transported
by the original matrix-marked classifier group isomorphism. No final right
matrix is applied here. -/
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
local instance prefixMiddleUpperLevel : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
local instance prefixMiddleGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance prefixMiddleGroundH : Algebra R H.carrier := outgoingSourceGroundAlgebra R H
local instance prefixMiddleGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
local instance prefixMiddleGroundTgt : Algebra R Tgt.carrier := outgoingSourceGroundAlgebra R Tgt
local instance prefixMiddleNoethD : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance prefixMiddleNoethH : IsNoetherianRing H.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R H
local instance prefixMiddleNoethE : IsNoetherianRing E.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R E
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
local notation "hA" => originalScalarPaddedMatrixPrefixMiddle_sourceFirst R hlj hthreeL H PJ b
local notation "hB" => originalScalarPaddedMatrixPrefixMiddle_sourceSecond R hlj hthreeL H PJ b
local notation "CN" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hk.symm) (ZMod (3*(d*N)))) C
local notation "JW" => cyclicMiddleMatrixSecondFamily R WH e d N he hd huN A0 B0 hb0 CN
local notation "JV" => cyclicMiddleMatrixSecondFamily R VN e d N he hd huN AN BN hbN CN
local notation "beta" => originalClassifierPointMiddleAlgebra R D E phi e d N he hl hk hthreeK C
local notation "hkU" => hk.trans (Nat.mul_left_comm 3 d N)
local notation "F0" => originalCyclicOutgoingFamily R E d N hd hkU

/-- The original algebra of the full unremarked word, not a surrogate point. -/
def originalScalarPaddedMatrixPrefixMiddleAlgebra : Tgt.carrier →ₐ[R] H.carrier :=
  (beta).comp (originalCyclicOutgoingAlgebra R E d N hd hkU Tgt hi)
local notation "gamma" => originalScalarPaddedMatrixPrefixMiddleAlgebra R hlj hthreeL D H E Tgt P e d N he hd hl hk hi hthreeK C

include hP hj in
 theorem originalScalarPaddedMatrixPrefixMiddle_coefficient :
    Spec.map (CommRingCat.ofHom (AlgHom.toRingHom gamma)) ≫ Tgt.baseMap =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R (JW)).toRingHom) := by
  obtain ⟨E0, hAA, hBB⟩ := originalScalarPaddedMatrixPrefixMiddle_sourceIso_exists R hlj hthreeL H PJ b
  have ha := congrArg (fun z => z.left) hAA
  have hb := congrArg (fun z => z.left) hBB
  have hs := cyclicMiddleMatrixSourceCarrier_classifier R WH VN e d N he hd huN A0 B0 AN BN hb0 hbN E0 ha hb CN
  have hc2 := originalClassifierPointMiddleCoefficient_classifier R D E MJ phi hc U0 V0 hU hV e d N he hd hl hk hthreeK hbM C
  rw [originalScalarPaddedMatrixPrefixMiddleAlgebra, nativeAlgHomSpec_comp,
    originalCyclicOutgoingAlgebra_spec, Category.assoc,
    (originalCyclicOutgoingMap_spec R E d N hd hkU Tgt hi).1]
  exact hc2.symm.trans (congrArg (fun f => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))) hs).symm

include hP hj in
 theorem originalScalarPaddedMatrixPrefixMiddle_first :
    Spec.map (CommRingCat.ofHom (AlgHom.toRingHom gamma)) ≫ Tgt.first.val =
      (classifierProjectedSection R (JW)
        (cyclicMiddleMatrixHigherFirst R WH e d N he hd huN A0 B0 hb0 CN)).val := by
  obtain ⟨E0, hAA, hBB⟩ := originalScalarPaddedMatrixPrefixMiddle_sourceIso_exists R hlj hthreeL H PJ b
  have ha := congrArg (fun z => z.left) hAA
  have hb := congrArg (fun z => z.left) hBB
  have hs := cyclicMiddleMatrixSourceCarrier_projected_first R WH VN e d N he hd huN A0 B0 AN BN hb0 hbN E0 ha hb CN
  have hsec := originalClassifierPointMiddleCoefficient_projectedFirst R D E MJ phi hc U0 V0 hU hV e d N he hd hl hk hthreeK hbM C
  rw [originalScalarPaddedMatrixPrefixMiddleAlgebra, nativeAlgHomSpec_comp,
    originalCyclicOutgoingAlgebra_spec, Category.assoc,
    (originalCyclicOutgoingMap_spec R E d N hd hkU Tgt hi).2.1]
  exact hsec.symm.trans hs.symm

include hP hj in
 theorem originalScalarPaddedMatrixPrefixMiddle_second :
    Spec.map (CommRingCat.ofHom (AlgHom.toRingHom gamma)) ≫ Tgt.second.val =
      (classifierProjectedSection R (JW)
        (cyclicMiddleMatrixHigherSecond R WH e d N he hd huN A0 B0 hb0 CN)).val := by
  obtain ⟨E0, hAA, hBB⟩ := originalScalarPaddedMatrixPrefixMiddle_sourceIso_exists R hlj hthreeL H PJ b
  have ha := congrArg (fun z => z.left) hAA
  have hb := congrArg (fun z => z.left) hBB
  have hs := cyclicMiddleMatrixSourceCarrier_projected_second R WH VN e d N he hd huN A0 B0 AN BN hb0 hbN E0 ha hb CN
  have hsec := originalClassifierPointMiddleCoefficient_projectedSecond R D E MJ phi hc U0 V0 hU hV e d N he hd hl hk hthreeK hbM C
  rw [originalScalarPaddedMatrixPrefixMiddleAlgebra, nativeAlgHomSpec_comp,
    originalCyclicOutgoingAlgebra_spec, Category.assoc,
    (originalCyclicOutgoingMap_spec R E d N hd hkU Tgt hi).2.2]
  exact hsec.symm.trans hs.symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMatrixPrefixMiddle_coefficient
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMatrixPrefixMiddle_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMatrixPrefixMiddle_second
