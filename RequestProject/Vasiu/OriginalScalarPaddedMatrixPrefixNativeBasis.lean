import RequestProject.Vasiu.OriginalStageMatrixNativeGroupIso
import RequestProject.Vasiu.NativeGroupObjectIsoBasisAlignment
import RequestProject.Vasiu.NativeFullBasisMatrixIndexHom
import RequestProject.Vasiu.OriginalPrescribedStageMatrixBasis
import RequestProject.Vasiu.OriginalMarkedClassifierNativeMultiples
import RequestProject.Vasiu.NativeScalarPaddedMiddleDescent

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
variable (H : OriginalPrescribedDrinfeldAlgebra R j) (hthree : 3∣j.val)
local instance scalarPaddedMatrixPrefixNativeBasisGround : Algebra R H.carrier := outgoingSourceGroundAlgebra R H
local instance scalarPaddedMatrixPrefixNativeBasisLevel : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
variable (PJ : Matrix.GeneralLinearGroup (Fin 2) (ZMod j.val)) (b : ℕ) [NeZero b]
local notation "W" => originalStageNativeCurve R H
local notation "GW" => projectiveCommGroupScheme W
local notation "AH" => originalStageNativeFirst R H
local notation "BH" => originalStageNativeSecond R H
local notation "AP" => CommGroupSchemeOver.matrixFirstSection GW (𝟙 _) AH BH (Units.val PJ)
local notation "BP" => CommGroupSchemeOver.matrixSecondSection GW (𝟙 _) AH BH (Units.val PJ)
local notation "MJ" => originalStageMatrixMarkedFamily R H hthree PJ
local notation "UJ" => originalStageMatrixFirst R H PJ
local notation "VJ" => originalStageMatrixSecond R H PJ
local notation "GJ" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family MJ)
local notation "U0" => GoodReductionJacobian.RelativeGroupLaw.nsmul (CommGroupSchemeOver.toAnthropicRelativeGroupLaw GJ) (𝟙 _) (b*b) UJ
local notation "V0" => GoodReductionJacobian.RelativeGroupLaw.nsmul (CommGroupSchemeOver.toAnthropicRelativeGroupLaw GJ) (𝟙 _) (b*b) VJ
local notation "A0" => nativeScalarPaddedReducedSection W b AP
local notation "B0" => nativeScalarPaddedReducedSection W b BP
local notation "E" => originalStageMatrixNativeGroupIso R H hthree PJ
local notation "NV" => classifierNativeCurve R MJ
local notation "GN" => projectiveCommGroupScheme NV

theorem originalScalarPaddedMatrixPrefixNative_first :
    schemeHomOverToOverHom A0 ≫ (E).hom.hom.hom =
      schemeHomOverToOverHom (classifierNativeSection R MJ U0) := by
  rw [classifierNativeSection_nsmul]
  simp only [nativeScalarPaddedReducedSection,CommGroupSchemeOver.toAnthropicRelativeGroupLaw_nsmul,
    MonObj.pow_comp,originalStageMatrixNativeGroupIso_first]

theorem originalScalarPaddedMatrixPrefixNative_second :
    schemeHomOverToOverHom B0 ≫ (E).hom.hom.hom =
      schemeHomOverToOverHom (classifierNativeSection R MJ V0) := by
  rw [classifierNativeSection_nsmul]
  simp only [nativeScalarPaddedReducedSection,CommGroupSchemeOver.toAnthropicRelativeGroupLaw_nsmul,
    MonObj.pow_comp,originalStageMatrixNativeGroupIso_second]

variable (L : ℕ) [NeZero L] (hL : 2≤L) (hj : j.val=L*(b*b))
include hj in
theorem originalScalarPaddedMatrixPrefixNative_upper_unit : IsUnit ((L*(b*b):ℕ):H.carrier) := by
  rw [←hj]
  exact originalStageNative_level_isUnit R H

include hj in
theorem originalScalarPaddedMatrixPrefixNative_upper_basis :
    (GW).IsDrinfeldBasisOver (L*(b*b)) (𝟙 _) AP BP := by
  rw [←hj]
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  letI : IsProper (structureMorphism W) := structureMorphism_isProper _
  letI : IsSeparated (GW).hom := inferInstanceAs (IsSeparated (structureMorphism W))
  exact (originalStageNative_isDrinfeldBasis R H).matrix GW j.two_le PJ

include hj in
theorem originalScalarPaddedMatrixPrefixNative_classifier_upper_basis :
    (GN).IsDrinfeldBasisOver (L*(b*b)) (𝟙 _)
      (classifierNativeSection R MJ UJ) (classifierNativeSection R MJ VJ) := by
  rw [←hj]
  exact (classifierNativeSection_basis_iff R MJ j.val UJ VJ).mpr
    (originalStageMatrix_basis R H PJ)

include hL hj in
theorem originalScalarPaddedMatrixPrefixNative_native_basis :
    (GN).IsDrinfeldBasisOver L (𝟙 _)
      (classifierNativeSection R MJ U0) (classifierNativeSection R MJ V0) := by
  have hfull := originalScalarPaddedMatrixPrefixNative_classifier_upper_basis R H hthree PJ b L hj
  have hr := nativeScalarPadded_reduced_basis NV L b hL
    (originalScalarPaddedMatrixPrefixNative_upper_unit R H b L hj)
    (classifierNativeSection R MJ UJ) (classifierNativeSection R MJ VJ) hfull
  simpa only [classifierNativeSection_nsmul] using! hr

include hL hj in
theorem originalScalarPaddedMatrixPrefixNative_basis :
    (GJ).IsDrinfeldBasisOver L (𝟙 _) U0 V0 :=
  (classifierNativeSection_basis_iff R MJ L U0 V0).mp
    (originalScalarPaddedMatrixPrefixNative_native_basis R H hthree PJ b L hL hj)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMatrixPrefixNative_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMatrixPrefixNative_second
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMatrixPrefixNative_basis
