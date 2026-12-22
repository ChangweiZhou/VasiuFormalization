import RequestProject.Vasiu.OriginalCyclicNestedStageCoefficientHigher
import RequestProject.Vasiu.OriginalMarkedClassifierProjectionBaseChange
import RequestProject.Vasiu.OriginalMarkedClassifierIsoProjection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual second outgoing quotient pulled along Out (without a swap) is
compared to the constructed nested second quotient. Source equation
and both generator alignments come from the original finite-stage maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {j k : UnitDrinfeldLevel R}
variable (D : OriginalPrescribedDrinfeldAlgebra R j) (E : OriginalPrescribedDrinfeldAlgebra R k)
local instance nestedProjectedNoetherianD : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance nestedProjectedNoetherianE : IsNoetherianRing E.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance nestedProjectedGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance nestedProjectedGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hj : j.val=e*(3*(d*N))) (hk : k.val=3*(d*N))

local notation "α" => AlgHom.toRingHom (originalCyclicOutgoingAlgebra R D e (d*N) he hj E hk)
local notation "WD" => originalStageNativeCurve R D
local notation "WE" => originalStageNativeCurve R E
local notation "AD" => originalStageNativeFirst R D
local notation "BD" => originalStageNativeSecond R D
local notation "AE" => originalStageNativeFirst R E
local notation "BE" => originalStageNativeSecond R E
local notation "huD" => originalStageNative_cyclicUpper_isUnit R D e (d*N) hj
local notation "hbD" => originalStageNative_cyclicUpper_basis R D e (d*N) hj
local notation "hkU" => originalNestedMiddleIndex d N hk
local notation "V" => cyclicNestedDegreeNativeCurve R WD e d N he huD AD BD hbD
local notation "P" => cyclicNestedDegreeNativeFirst R WD e d N he huD AD BD hbD
local notation "Q" => cyclicNestedDegreeNativeSecond R WD e d N he huD AD BD hbD

local notation "F0" => originalCyclicOutgoingFamily R E d N hd hkU
local notation "FS" => originalNestedStageSecondFamily R D e d N he hd hj

local notation "H0" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (F0))
local notation "HS" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (FS))
local notation "b" => Spec.map (CommRingCat.ofHom α)
local notation "ec" => originalNestedStageCoefficientGroupIso R D E e d N he hd hj hk

open OriginalMarkedFamily
local notation "ιc" => originalNestedStageCoefficientCarrierIso R D E e d N he hd hj hk
local notation "hιc" => originalNestedStageCoefficientCarrierIso_spec R D E e d N he hd hj hk
local notation "φ" => originalCyclicOutgoingAlgebra R D e (d*N) he hj E hk

theorem originalNestedStageCoefficient_classifier :
    Spec.map (CommRingCat.ofHom (classifierAlgHom R (FS)).toRingHom) =
      b ≫ Spec.map (CommRingCat.ofHom (classifierAlgHom R (F0)).toRingHom) := by
  have hc := ((classifierAlgHom_eq_iff R (FS) ((F0).baseChange α)).2 ⟨ιc,hιc⟩).trans
    (classifierAlgHom_baseChange R (F0) φ)
  rw [hc,nativeAlgHomSpec_comp]

theorem originalNestedStageCoefficient_projectedFirst :
    (classifierProjectedSection R (FS) (originalNestedStageHigherFirst R D e d N he hd hj)).val =
      b ≫ (classifierProjectedSection R (F0) (originalCyclicOutgoingFirst R E d N hd hkU)).val := by
  have hsec := originalNestedStageCoefficient_higherFirst R D E e d N he hd hj hk
  exact (classifierProjectedSection_markedIso R (FS) ((F0).baseChange α) ιc hιc _ _ hsec).trans
    (classifierProjectedSection_baseChange R (F0) φ _)

theorem originalNestedStageCoefficient_projectedSecond :
    (classifierProjectedSection R (FS) (originalNestedStageHigherSecond R D e d N he hd hj)).val =
      b ≫ (classifierProjectedSection R (F0) (originalCyclicOutgoingSecond R E d N hd hkU)).val := by
  have hsec := originalNestedStageCoefficient_higherSecond R D E e d N he hd hj hk
  exact (classifierProjectedSection_markedIso R (FS) ((F0).baseChange α) ιc hιc _ _ hsec).trans
    (classifierProjectedSection_baseChange R (F0) φ _)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStageCoefficient_classifier
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStageCoefficient_projectedFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalNestedStageCoefficient_projectedSecond
