import RequestProject.Vasiu.NativeCyclicMiddleMatrixCoefficientClassifier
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
local instance classifierPointMiddleInputNoethD : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance classifierPointMiddleInputNoethE : IsNoetherianRing E.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance classifierPointMiddleInputGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance classifierPointMiddleInputGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
variable {T : Type} [CommRing T] [IsNoetherianRing T] [Algebra R T]
variable (M : OriginalMarkedFamily T) (phi : D.carrier →ₐ[R] T)
variable (hc : Spec.map (CommRingCat.ofHom (AlgHom.toRingHom phi)) ≫ D.baseMap =
  Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom))
variable (U V : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
variable (hU : Spec.map (CommRingCat.ofHom (AlgHom.toRingHom phi)) ≫ D.first.val = (classifierProjectedSection R M U).val)
variable (hV : Spec.map (CommRingCat.ofHom (AlgHom.toRingHom phi)) ≫ D.second.val = (classifierProjectedSection R M V).val)
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2≤e)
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

def originalClassifierPointMiddleAlgebra : E.carrier →ₐ[R] T :=
  phi.comp (originalCyclicOutgoingMatrixAlgebra R D e (d*N) he hj E hk hthree C)
local notation "beta" => originalClassifierPointMiddleAlgebra R D E phi e d N he hj hk hthree C
local notation "s" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom beta))

include hc hU hV in
theorem originalClassifierPointMiddle_nativeCoefficient :
    s ≫ E.baseMap = Spec.map (CommRingCat.ofHom (classifierAlgHom R MS).toRingHom) := by
  rw [originalClassifierPointMiddleAlgebra,nativeAlgHomSpec_comp,Category.assoc,
    originalMiddleStage_nativeCoefficient]
  exact (cyclicMiddleMatrixCoefficient_classifier R WD phi VN hcurve e d N he huD AD BD
    AN BN hA hB hbD hbN CN).symm

include hc hU hV in
theorem originalClassifierPointMiddle_projectedFirst :
    s ≫ E.first.val = (classifierProjectedSection R MS US).val := by
  rw [originalClassifierPointMiddleAlgebra,nativeAlgHomSpec_comp,Category.assoc,
    originalMiddleStage_projectedFirst]
  exact (cyclicMiddleMatrixCoefficient_projectedFirst R WD phi VN hcurve e d N he huD AD BD
    AN BN hA hB hbD hbN CN).symm

include hc hU hV in
theorem originalClassifierPointMiddle_projectedSecond :
    s ≫ E.second.val = (classifierProjectedSection R MS VS).val := by
  rw [originalClassifierPointMiddleAlgebra,nativeAlgHomSpec_comp,Category.assoc,
    originalMiddleStage_projectedSecond]
  exact (cyclicMiddleMatrixCoefficient_projectedSecond R WD phi VN hcurve e d N he huD AD BD
    AN BN hA hB hbD hbN CN).symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalClassifierPointMiddle_nativeCoefficient
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalClassifierPointMiddle_projectedFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalClassifierPointMiddle_projectedSecond
