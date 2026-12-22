import RequestProject.Vasiu.NativeCyclicMiddleMatrixCoefficientClassifier
import RequestProject.Vasiu.OriginalStageScalarPaddedInput
import RequestProject.Vasiu.OriginalCyclicMiddleStageInput

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {l j k : UnitDrinfeldLevel R} (hlj : l ≤ j) (hthreeL : 3 ∣ l.val)
variable (D : OriginalPrescribedDrinfeldAlgebra R l) (H : OriginalPrescribedDrinfeldAlgebra R j)
variable (E : OriginalPrescribedDrinfeldAlgebra R k)
local instance originalScalarPaddedMiddleStageInputToken1 : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance originalScalarPaddedMiddleStageInputToken2 : IsNoetherianRing H.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R H
local instance originalScalarPaddedMiddleStageInputToken3 : IsNoetherianRing E.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance originalScalarPaddedMiddleStageInputToken4 : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance originalScalarPaddedMiddleStageInputToken5 : Algebra R H.carrier := outgoingSourceGroundAlgebra R H
local instance originalScalarPaddedMiddleStageInputToken6 : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
variable (e d N b : ℕ) [NeZero e] [NeZero d] [NeZero N] [NeZero b]
variable (he : 2 ≤ e) (hl : l.val=e*(3*(d*N))) (hj : j.val=l.val*(b*b))
variable (hk : k.val=3*(d*N)) (hthree : 3 ∣ k.val)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod k.val))
local notation "WD" => originalStageNativeCurve R D
local notation "WH" => originalStageNativeCurve R H
local notation "AD" => originalStageNativeFirst R D
local notation "BD" => originalStageNativeSecond R D
local notation "AH" => originalStageNativeFirst R H
local notation "BH" => originalStageNativeSecond R H
local notation "A0" => nativeScalarPaddedReducedSection WH b AH
local notation "B0" => nativeScalarPaddedReducedSection WH b BH
local notation "huD" => originalStageNative_cyclicUpper_isUnit R D e (d*N) hl
local notation "hbD" => originalStageNative_cyclicUpper_basis R D e (d*N) hl
local notation "CN" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hk.symm) (ZMod (3*(d*N)))) C
local notation "tau" => originalCyclicOutgoingGroundTransition R hlj hthreeL D H
local notation "hcurve" => originalStageNativeCurve_transition R hlj hthreeL D H

include hl hj in
theorem originalScalarPaddedMiddle_unit : IsUnit ((e*(3*(d*N))*(b*b):ℕ):H.carrier) := by
  rw [← hl,← hj]
  exact originalStageNative_level_isUnit R H

include hl hj in
theorem originalScalarPaddedMiddle_basis :
    (projectiveCommGroupScheme WH).IsDrinfeldBasisOver (e*(3*(d*N))*(b*b)) (𝟙 _) AH BH := by
  rw [← hl,← hj]
  exact originalStageNative_isDrinfeldBasis R H

local notation "huH" => originalScalarPaddedMiddle_unit R H e d N b hl hj
local notation "hbH" => originalScalarPaddedMiddle_basis R H e d N b hl hj
local notation "hu0" => nativeScalarPadded_level_unit (R:=H.carrier) (e*(3*(d*N))) b huH
local notation "h0" => nativeScalarPadded_reduced_basis WH (e*(3*(d*N))) b
  (nativeScalarPaddedMiddle_level_bound e d N he) huH AH BH hbH
local notation "hA" => originalStageScalarPadded_first R hlj hthreeL D H b hj
local notation "hB" => originalStageScalarPadded_second R hlj hthreeL D H b hj
local notation "MC" => cyclicMiddleMatrixMarkedSource WH e d N he hu0 A0 B0 h0 CN
local notation "UC" => cyclicMiddleMatrixFirst WH e d N he hu0 A0 B0 h0 CN
local notation "VC" => cyclicMiddleMatrixSecond WH e d N he hu0 A0 B0 h0 CN

def originalScalarPaddedMiddleAlgebra : E.carrier →ₐ[R] H.carrier :=
  (tau).comp (originalCyclicOutgoingMatrixAlgebra R D e (d*N) he hl E hk hthree C)
local notation "beta" => originalScalarPaddedMiddleAlgebra R hlj hthreeL D H E e d N he hl hk hthree C
local notation "s" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom beta))

theorem originalScalarPaddedMiddle_nativeCoefficient :
    s ≫ E.baseMap = Spec.map (CommRingCat.ofHom (OriginalMarkedFamily.classifierAlgHom R MC).toRingHom) := by
  rw [originalScalarPaddedMiddleAlgebra,nativeAlgHomSpec_comp,Category.assoc,
    originalMiddleStage_nativeCoefficient]
  exact (cyclicMiddleMatrixCoefficient_classifier R WD tau WH hcurve e d N he huD AD BD
    A0 B0 hA hB hbD h0 CN).symm

theorem originalScalarPaddedMiddle_projectedFirst :
    s ≫ E.first.val = (OriginalMarkedFamily.classifierProjectedSection R MC UC).val := by
  rw [originalScalarPaddedMiddleAlgebra,nativeAlgHomSpec_comp,Category.assoc,
    originalMiddleStage_projectedFirst]
  exact (cyclicMiddleMatrixCoefficient_projectedFirst R WD tau WH hcurve e d N he huD AD BD
    A0 B0 hA hB hbD h0 CN).symm

theorem originalScalarPaddedMiddle_projectedSecond :
    s ≫ E.second.val = (OriginalMarkedFamily.classifierProjectedSection R MC VC).val := by
  rw [originalScalarPaddedMiddleAlgebra,nativeAlgHomSpec_comp,Category.assoc,
    originalMiddleStage_projectedSecond]
  exact (cyclicMiddleMatrixCoefficient_projectedSecond R WD tau WH hcurve e d N he huD AD BD
    A0 B0 hA hB hbD h0 CN).symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMiddle_nativeCoefficient
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMiddle_projectedFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMiddle_projectedSecond
