import RequestProject.Vasiu.OriginalScalarPaddedMatrixPrefixInput
import RequestProject.Vasiu.OriginalScalarPaddedMatrixPrefixNativeBasis
import RequestProject.Vasiu.OriginalCyclicOutgoingSwapPoint

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual original source matrix-prefix group isomorphism, with a typed native
carrier interface and both scalar-reduced section alignments. No full quotient
word comparison is asserted by this module. -/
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
local instance prefixMiddleAlignmentUpperLevel : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
local instance prefixMiddleAlignmentGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance prefixMiddleAlignmentGroundH : Algebra R H.carrier := outgoingSourceGroundAlgebra R H
local instance prefixMiddleAlignmentGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
local instance prefixMiddleAlignmentGroundTgt : Algebra R Tgt.carrier := outgoingSourceGroundAlgebra R Tgt
local instance prefixMiddleAlignmentNoethD : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance prefixMiddleAlignmentNoethH : IsNoetherianRing H.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R H
local instance prefixMiddleAlignmentNoethE : IsNoetherianRing E.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R E
variable (P : Matrix.GeneralLinearGroup (Fin 2) (ZMod l.val))
variable (PJ : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val))
variable (hP : Matrix.GeneralLinearGroup.map (ZMod.castHom hlj (ZMod l.val)) PJ=P)
variable (e d N b : ℕ) [NeZero e] [NeZero d] [NeZero N] [NeZero b]
variable (he : 2≤e) (hd : 2≤d)
variable (hl : l.val=e*(3*(d*N))) (hj : j.val=l.val*(b*b))
variable (hk : k.val=3*(d*N)) (hi : i.val=3*N) (hthreeK : 3∣k.val)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod k.val))
local notation "MJ" => originalStageMatrixMarkedFamily R H (hthreeL.trans hlj) PJ
local notation "UJ" => originalStageMatrixFirst R H PJ
local notation "VJ" => originalStageMatrixSecond R H PJ
local notation "GJ" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family MJ)
local notation "U0" => GoodReductionJacobian.RelativeGroupLaw.nsmul (CommGroupSchemeOver.toAnthropicRelativeGroupLaw GJ) (𝟙 _) (b*b) UJ
local notation "V0" => GoodReductionJacobian.RelativeGroupLaw.nsmul (CommGroupSchemeOver.toAnthropicRelativeGroupLaw GJ) (𝟙 _) (b*b) VJ
local notation "VN" => classifierNativeCurve R MJ
local notation "AN" => classifierNativeSection R MJ U0
local notation "BN" => classifierNativeSection R MJ V0
local notation "WH" => originalStageNativeCurve R H
local notation "GW" => projectiveCommGroupScheme WH
local notation "AH" => originalStageNativeFirst R H
local notation "BH" => originalStageNativeSecond R H
local notation "AP" => CommGroupSchemeOver.matrixFirstSection GW (𝟙 _) AH BH (Units.val PJ)
local notation "BP" => CommGroupSchemeOver.matrixSecondSection GW (𝟙 _) AH BH (Units.val PJ)
local notation "A0" => nativeScalarPaddedReducedSection WH b AP
local notation "B0" => nativeScalarPaddedReducedSection WH b BP
local notation "EJ" => originalStageMatrixNativeGroupIso R H (hthreeL.trans hlj) PJ
local notation "hA" => originalScalarPaddedMatrixPrefixNative_first R H (hthreeL.trans hlj) PJ b
local notation "hB" => originalScalarPaddedMatrixPrefixNative_second R H (hthreeL.trans hlj) PJ b
def originalScalarPaddedMatrixPrefixMiddle_sourceIso :
    Grp.mk (projectiveCommGroupScheme WH).overObj ≅
      Grp.mk (projectiveCommGroupScheme VN).overObj := EJ
local notation "EE" => originalScalarPaddedMatrixPrefixMiddle_sourceIso R hlj hthreeL H PJ

theorem originalScalarPaddedMatrixPrefixMiddle_sourceIso_hom_left :
    (EE).hom.hom.hom.left = (EJ).hom.hom.hom.left := rfl

theorem originalScalarPaddedMatrixPrefixMiddle_sourceFirst :
    schemeHomOverToOverHom A0 ≫ (EE).hom.hom.hom = schemeHomOverToOverHom AN := by
  have hraw := originalScalarPaddedMatrixPrefixNative_first R H (hthreeL.trans hlj) PJ b
  have hh := congrArg (fun z => z.left) hraw
  apply Over.OverMorphism.ext
  change (A0).val ≫ (EE).hom.hom.hom.left = (AN).val
  rw [originalScalarPaddedMatrixPrefixMiddle_sourceIso_hom_left]
  exact hh

theorem originalScalarPaddedMatrixPrefixMiddle_sourceSecond :
    schemeHomOverToOverHom B0 ≫ (EE).hom.hom.hom = schemeHomOverToOverHom BN := by
  have hraw := originalScalarPaddedMatrixPrefixNative_second R H (hthreeL.trans hlj) PJ b
  have hh := congrArg (fun z => z.left) hraw
  apply Over.OverMorphism.ext
  change (B0).val ≫ (EE).hom.hom.hom.left = (BN).val
  rw [originalScalarPaddedMatrixPrefixMiddle_sourceIso_hom_left]
  exact hh

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMatrixPrefixMiddle_sourceFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMatrixPrefixMiddle_sourceSecond
