import RequestProject.Vasiu.OriginalClassifierPointMiddleMatrixInput
import RequestProject.Vasiu.NativeCyclicMiddleMatrixHigherSections
import RequestProject.Vasiu.OriginalClassifierPointHigherHigherComparison
import RequestProject.Vasiu.OriginalClassifierPointHigherMarkedComparison
import RequestProject.Vasiu.OriginalCyclicMiddleStageInput

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! An actual original-source classifier point, with both original section
readbacks, may prefix the outgoing/middle-matrix word. Its native source model
is supplied by the classifier, not identified with an unrelated cubic. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {j k : UnitDrinfeldLevel R}
variable (D : OriginalPrescribedDrinfeldAlgebra R j) (E : OriginalPrescribedDrinfeldAlgebra R k)
local instance classifierPointMiddleCoefficientNoethD : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance classifierPointMiddleCoefficientNoethE : IsNoetherianRing E.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance classifierPointMiddleCoefficientGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance classifierPointMiddleCoefficientGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
variable {T : Type} [CommRing T] [IsNoetherianRing T] [Algebra R T]
variable (M : OriginalMarkedFamily T) (phi : D.carrier →ₐ[R] T)
variable (hc : Spec.map (CommRingCat.ofHom (AlgHom.toRingHom phi)) ≫ D.baseMap =
  Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom))
variable (U V : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
variable (hU : Spec.map (CommRingCat.ofHom (AlgHom.toRingHom phi)) ≫ D.first.val = (classifierProjectedSection R M U).val)
variable (hV : Spec.map (CommRingCat.ofHom (AlgHom.toRingHom phi)) ≫ D.second.val = (classifierProjectedSection R M V).val)
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2≤e) (hd : 2≤d)
variable (hj : j.val=e*(3*(d*N))) (hk : k.val=3*(d*N)) (hthree : 3∣k.val)
variable (hbM : M.family.toCommGroupSchemeOver.IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) U V)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod k.val))
local notation "WD" => originalStageNativeCurve R D
local notation "AD" => originalStageNativeFirst R D
local notation "BD" => originalStageNativeSecond R D
local notation "huD" => originalStageNative_cyclicUpper_isUnit R D e (d*N) hj
local notation "hbD" => originalStageNative_cyclicUpper_basis R D e (d*N) hj
local notation "VN" => classifierNativeCurve R M
local notation "AN" => classifierNativeSection R M U
local notation "BN" => classifierNativeSection R M V
local notation "hcurve" => classifierPoint_nativeCurve R D M (AlgHom.toRingHom phi) hc
local notation "hA" => classifierPointNativeCoefficientSection_eq R D M (AlgHom.toRingHom phi) hc (OriginalPrescribedDrinfeldAlgebra.first D) U hU
local notation "hB" => classifierPointNativeCoefficientSection_eq R D M (AlgHom.toRingHom phi) hc (OriginalPrescribedDrinfeldAlgebra.second D) V hV
local notation "hbN" => Iff.mpr (classifierNativeSection_basis_iff R M (e*(3*(d*N))) U V) hbM
local notation "huN" => cyclicCoefficient_level_unit (AlgHom.toRingHom phi) (e*(3*(d*N))) huD
local notation "CN" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hk.symm) (ZMod (3*(d*N)))) C
local notation "MS" => cyclicMiddleMatrixMarkedSource VN e d N he huN AN BN hbN CN
local notation "US" => cyclicMiddleMatrixFirst VN e d N he huN AN BN hbN CN
local notation "VS" => cyclicMiddleMatrixSecond VN e d N he huN AN BN hbN CN

local notation "beta" => originalClassifierPointMiddleAlgebra R D E phi e d N he hj hk hthree C
local notation "s" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom beta))
open OriginalMarkedFamily
local notation "hkU" => Eq.trans hk (Nat.mul_left_comm 3 d N)
local notation "huE" => originalStageNative_cyclicUpper_isUnit R E d N hkU
local notation "hbE" => originalStageNative_cyclicUpper_basis R E d N hkU
local notation "hc2" => originalClassifierPointMiddle_nativeCoefficient R D E M phi hc U V hU hV e d N he hj hk hthree hbM C
local notation "hP2" => originalClassifierPointMiddle_projectedFirst R D E M phi hc U V hU hV e d N he hj hk hthree hbM C
local notation "hQ2" => originalClassifierPointMiddle_projectedSecond R D E M phi hc U V hU hV e d N he hj hk hthree hbM C
local notation "FS" => cyclicMiddleMatrixSecondFamily R VN e d N he hd huN AN BN hbN CN
local notation "F0" => originalCyclicOutgoingFamily R E d N hd hkU

theorem originalClassifierPointMiddle_inputBasis :
    (MS).family.toCommGroupSchemeOver.IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) US VS := by
  rw [← Nat.mul_left_comm 3 d N]
  exact cyclicMiddleMatrix_basis VN e d N he huN AN BN hbN CN

local notation "hbMS" => originalClassifierPointMiddle_inputBasis R D M phi U V e d N he hj hk hbM C

def originalClassifierPointMiddleCoefficientCarrierIso :
    (FS).family.carrier ≅ ((F0).baseChange (AlgHom.toRingHom beta)).family.carrier :=
  classifierPointHigherCoefficientCarrierIso R E MS (AlgHom.toRingHom beta) hc2 d N hd huE
    E.first E.second US VS hP2 hQ2 hbE hbMS

theorem originalClassifierPointMiddleCoefficientCarrierIso_spec :
    AbelianSchemeCore.OriginalMarkedCarrierComparison (FS).family
      ((F0).baseChange (AlgHom.toRingHom beta)).family
      (FS).first (FS).second ((F0).baseChange (AlgHom.toRingHom beta)).first
      ((F0).baseChange (AlgHom.toRingHom beta)).second
      (originalClassifierPointMiddleCoefficientCarrierIso R D E M phi hc U V hU hV e d N he hd hj hk hthree hbM C) :=
  classifierPointHigherCoefficientCarrierIso_spec R E MS (AlgHom.toRingHom beta) hc2 d N hd huE
    E.first E.second US VS hP2 hQ2 hbE hbMS

theorem originalClassifierPointMiddleCoefficient_higherFirst :
    (cyclicMiddleMatrixHigherFirst R VN e d N he hd huN AN BN hbN CN).val ≫
      (originalClassifierPointMiddleCoefficientCarrierIso R D E M phi hc U V hU hV e d N he hd hj hk hthree hbM C).hom =
    ((F0).family.localMarkedLiftSection s (originalCyclicOutgoingFirst R E d N hd hkU)).val :=
  classifierPointHigherCoefficient_higherFirst R E MS (AlgHom.toRingHom beta) hc2 d N hd huE
    E.first E.second US VS hP2 hQ2 hbE hbMS

theorem originalClassifierPointMiddleCoefficient_higherSecond :
    (cyclicMiddleMatrixHigherSecond R VN e d N he hd huN AN BN hbN CN).val ≫
      (originalClassifierPointMiddleCoefficientCarrierIso R D E M phi hc U V hU hV e d N he hd hj hk hthree hbM C).hom =
    ((F0).family.localMarkedLiftSection s (originalCyclicOutgoingSecond R E d N hd hkU)).val :=
  classifierPointHigherCoefficient_higherSecond R E MS (AlgHom.toRingHom beta) hc2 d N hd huE
    E.first E.second US VS hP2 hQ2 hbE hbMS

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalClassifierPointMiddleCoefficientCarrierIso_spec
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalClassifierPointMiddleCoefficient_higherFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalClassifierPointMiddleCoefficient_higherSecond
