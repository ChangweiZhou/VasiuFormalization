import RequestProject.Vasiu.OriginalCyclicMiddleStageInput
import RequestProject.Vasiu.NativeCyclicMiddleMatrixHigherSections
import RequestProject.Vasiu.OriginalClassifierPointHigherHigherComparison

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual Out–matrix pullback of the next outgoing quotient is compared
to the exact middle-matrix second family, with ordered higher readbacks. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {j k : UnitDrinfeldLevel R}
variable (D : OriginalPrescribedDrinfeldAlgebra R j) (E : OriginalPrescribedDrinfeldAlgebra R k)
local instance middleStageCoefficientTokenNoetherianD : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance middleStageCoefficientTokenNoetherianE : IsNoetherianRing E.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance middleStageCoefficientTokenGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance middleStageCoefficientTokenGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hj : j.val=e*(3*(d*N))) (hk : k.val=3*(d*N))

variable (hthree : 3 ∣ k.val) (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod k.val))
local instance middleStageCoefficientLevel : NeZero k.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) k.two_le)⟩
local notation "WD" => originalStageNativeCurve R D
local notation "AD" => originalStageNativeFirst R D
local notation "BD" => originalStageNativeSecond R D
local notation "huD" => originalStageNative_cyclicUpper_isUnit R D e (d*N) hj
local notation "hbD" => originalStageNative_cyclicUpper_basis R D e (d*N) hj
local notation "CN" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hk.symm) (ZMod (3*(d*N)))) C
local notation "M0" => originalCyclicOutgoingFamily R D e (d*N) he hj
local notation "U0" => originalCyclicOutgoingFirst R D e (d*N) he hj
local notation "V0" => originalCyclicOutgoingSecond R D e (d*N) he hj
local notation "G0" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family M0)
local notation "MC" => cyclicMiddleMatrixMarkedSource WD e d N he huD AD BD hbD CN
local notation "UC" => cyclicMiddleMatrixFirst WD e d N he huD AD BD hbD CN
local notation "VC" => cyclicMiddleMatrixSecond WD e d N he huD AD BD hbD CN
local notation "β" => originalCyclicOutgoingMatrixAlgebra R D e (d*N) he hj E hk hthree C
local notation "b" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom β))
local notation "BC3" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_mul_right 3 (d*N)) (ZMod 3)) CN

open OriginalMarkedFamily
local notation "hkU" => Eq.trans hk (Nat.mul_left_comm 3 d N)
local notation "huE" => originalStageNative_cyclicUpper_isUnit R E d N hkU
local notation "hbE" => originalStageNative_cyclicUpper_basis R E d N hkU
local notation "hc" => originalMiddleStage_nativeCoefficient R D E e d N he hj hk hthree C
local notation "hP" => originalMiddleStage_projectedFirst R D E e d N he hj hk hthree C
local notation "hQ" => originalMiddleStage_projectedSecond R D E e d N he hj hk hthree C
local notation "FS" => cyclicMiddleMatrixSecondFamily R WD e d N he hd huD AD BD hbD CN
local notation "F0" => originalCyclicOutgoingFamily R E d N hd hkU

theorem originalMiddleStage_inputBasis :
    (MC).family.toCommGroupSchemeOver.IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) UC VC := by
  rw [← Nat.mul_left_comm 3 d N]
  exact cyclicMiddleMatrix_basis WD e d N he huD AD BD hbD CN

local notation "hbMC" => originalMiddleStage_inputBasis R D e d N he hj hk C

def originalMiddleStageCoefficientCarrierIso :
    (FS).family.carrier ≅ ((F0).baseChange (AlgHom.toRingHom β)).family.carrier :=
  classifierPointHigherCoefficientCarrierIso R E MC (AlgHom.toRingHom β) hc d N hd huE
    E.first E.second UC VC hP hQ hbE hbMC

theorem originalMiddleStageCoefficientCarrierIso_spec :
    AbelianSchemeCore.OriginalMarkedCarrierComparison (FS).family
      ((F0).baseChange (AlgHom.toRingHom β)).family
      (FS).first (FS).second ((F0).baseChange (AlgHom.toRingHom β)).first
      ((F0).baseChange (AlgHom.toRingHom β)).second
      (originalMiddleStageCoefficientCarrierIso R D E e d N he hd hj hk hthree C) :=
  classifierPointHigherCoefficientCarrierIso_spec R E MC (AlgHom.toRingHom β) hc d N hd huE
    E.first E.second UC VC hP hQ hbE hbMC

theorem originalMiddleStageCoefficient_higherFirst :
    (cyclicMiddleMatrixHigherFirst R WD e d N he hd huD AD BD hbD CN).val ≫
      (originalMiddleStageCoefficientCarrierIso R D E e d N he hd hj hk hthree C).hom =
    ((F0).family.localMarkedLiftSection b (originalCyclicOutgoingFirst R E d N hd hkU)).val :=
  classifierPointHigherCoefficient_higherFirst R E MC (AlgHom.toRingHom β) hc d N hd huE
    E.first E.second UC VC hP hQ hbE hbMC

theorem originalMiddleStageCoefficient_higherSecond :
    (cyclicMiddleMatrixHigherSecond R WD e d N he hd huD AD BD hbD CN).val ≫
      (originalMiddleStageCoefficientCarrierIso R D E e d N he hd hj hk hthree C).hom =
    ((F0).family.localMarkedLiftSection b (originalCyclicOutgoingSecond R E d N hd hkU)).val :=
  classifierPointHigherCoefficient_higherSecond R E MC (AlgHom.toRingHom β) hc d N hd huE
    E.first E.second UC VC hP hQ hbE hbMC

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalMiddleStageCoefficientCarrierIso_spec
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalMiddleStageCoefficient_higherFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalMiddleStageCoefficient_higherSecond
