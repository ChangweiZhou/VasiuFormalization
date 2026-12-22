import RequestProject.Vasiu.OriginalScalarPaddedMiddleStageCoefficient
import RequestProject.Vasiu.OriginalMarkedClassifierProjectionBaseChange
import RequestProject.Vasiu.OriginalMarkedClassifierIsoProjection
import RequestProject.Vasiu.NativeCyclicMiddleMatrixHigherSections
import RequestProject.Vasiu.OriginalClassifierPointHigherHigherComparison
import RequestProject.Vasiu.OriginalStageScalarPaddedInput
import RequestProject.Vasiu.OriginalCyclicMiddleStageInput

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {l j k : UnitDrinfeldLevel R} (hlj : l ≤ j) (hthreeL : 3 ∣ l.val)
variable (D : OriginalPrescribedDrinfeldAlgebra R l) (H : OriginalPrescribedDrinfeldAlgebra R j)
variable (E : OriginalPrescribedDrinfeldAlgebra R k)
local instance originalScalarPaddedMiddleStageCoefficientClassifierToken1 : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance originalScalarPaddedMiddleStageCoefficientClassifierToken2 : IsNoetherianRing H.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R H
local instance originalScalarPaddedMiddleStageCoefficientClassifierToken3 : IsNoetherianRing E.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance originalScalarPaddedMiddleStageCoefficientClassifierToken4 : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance originalScalarPaddedMiddleStageCoefficientClassifierToken5 : Algebra R H.carrier := outgoingSourceGroundAlgebra R H
local instance originalScalarPaddedMiddleStageCoefficientClassifierToken6 : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
variable (e d N b : ℕ) [NeZero e] [NeZero d] [NeZero N] [NeZero b]
variable (he : 2 ≤ e) (hd : 2 ≤ d) (hl : l.val=e*(3*(d*N))) (hj : j.val=l.val*(b*b))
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

local notation "beta" => originalScalarPaddedMiddleAlgebra R hlj hthreeL D H E e d N he hl hk hthree C
local notation "s" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom beta))
open OriginalMarkedFamily
local notation "hkU" => Eq.trans hk (Nat.mul_left_comm 3 d N)
local notation "huE" => originalStageNative_cyclicUpper_isUnit R E d N hkU
local notation "hbE" => originalStageNative_cyclicUpper_basis R E d N hkU
local notation "hc" => originalScalarPaddedMiddle_nativeCoefficient R hlj hthreeL D H E e d N b he hl hj hk hthree C
local notation "hP" => originalScalarPaddedMiddle_projectedFirst R hlj hthreeL D H E e d N b he hl hj hk hthree C
local notation "hQ" => originalScalarPaddedMiddle_projectedSecond R hlj hthreeL D H E e d N b he hl hj hk hthree C
local notation "FS" => cyclicMiddleMatrixSecondFamily R WH e d N he hd hu0 A0 B0 h0 CN
local notation "F0" => originalCyclicOutgoingFamily R E d N hd hkU

local notation "ιc" => originalScalarPaddedMiddleCoefficientCarrierIso R hlj hthreeL D H E e d N b he hd hl hj hk hthree C
local notation "hιc" => originalScalarPaddedMiddleCoefficientCarrierIso_spec R hlj hthreeL D H E e d N b he hd hl hj hk hthree C

theorem originalScalarPaddedMiddleCoefficient_classifier :
    Spec.map (CommRingCat.ofHom (classifierAlgHom R (FS)).toRingHom) =
      s ≫ Spec.map (CommRingCat.ofHom (classifierAlgHom R (F0)).toRingHom) := by
  have hclass := ((classifierAlgHom_eq_iff R (FS) ((F0).baseChange (AlgHom.toRingHom beta))).2 ⟨ιc,hιc⟩).trans
    (classifierAlgHom_baseChange R (F0) beta)
  rw [hclass,nativeAlgHomSpec_comp]

theorem originalScalarPaddedMiddleCoefficient_projectedFirst :
    (classifierProjectedSection R (FS) (cyclicMiddleMatrixHigherFirst R WH e d N he hd hu0 A0 B0 h0 CN)).val =
      s ≫ (classifierProjectedSection R (F0) (originalCyclicOutgoingFirst R E d N hd hkU)).val := by
  have hsec := originalScalarPaddedMiddleCoefficient_higherFirst R hlj hthreeL D H E e d N b he hd hl hj hk hthree C
  exact (classifierProjectedSection_markedIso R (FS) ((F0).baseChange (AlgHom.toRingHom beta)) ιc hιc _ _ hsec).trans
    (classifierProjectedSection_baseChange R (F0) beta _)

theorem originalScalarPaddedMiddleCoefficient_projectedSecond :
    (classifierProjectedSection R (FS) (cyclicMiddleMatrixHigherSecond R WH e d N he hd hu0 A0 B0 h0 CN)).val =
      s ≫ (classifierProjectedSection R (F0) (originalCyclicOutgoingSecond R E d N hd hkU)).val := by
  have hsec := originalScalarPaddedMiddleCoefficient_higherSecond R hlj hthreeL D H E e d N b he hd hl hj hk hthree C
  exact (classifierProjectedSection_markedIso R (FS) ((F0).baseChange (AlgHom.toRingHom beta)) ιc hιc _ _ hsec).trans
    (classifierProjectedSection_baseChange R (F0) beta _)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMiddleCoefficient_classifier
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMiddleCoefficient_projectedFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalScalarPaddedMiddleCoefficient_projectedSecond
