import RequestProject.Vasiu.OriginalCyclicComplementaryStageCoefficientHigher
import RequestProject.Vasiu.OriginalMarkedClassifierProjectionBaseChange
import RequestProject.Vasiu.OriginalMarkedClassifierIsoProjection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual second outgoing quotient pulled along Out followed by S is
compared to the constructed complementary second quotient. Source equation
and both generator alignments come from the original finite-stage maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
variable {j k : UnitDrinfeldLevel R}
variable (D : OriginalPrescribedDrinfeldAlgebra R j) (E : OriginalPrescribedDrinfeldAlgebra R k)
local instance complementaryProjectedNoetherianD : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance complementaryProjectedNoetherianE : IsNoetherianRing E.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance complementaryProjectedGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance complementaryProjectedGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hj : j.val=d*(3*(d*N))) (hk : k.val=3*(d*N))

local notation "α" => AlgHom.toRingHom (originalCyclicOutgoingSwapAlgebra R D d (d*N) hd hj E hk)
local notation "WD" => originalStageNativeCurve R D
local notation "WE" => originalStageNativeCurve R E
local notation "AD" => originalStageNativeFirst R D
local notation "BD" => originalStageNativeSecond R D
local notation "AE" => originalStageNativeFirst R E
local notation "BE" => originalStageNativeSecond R E
local notation "huD" => originalStageNative_cyclicUpper_isUnit R D d (d*N) hj
local notation "hbD" => originalStageNative_cyclicUpper_basis R D d (d*N) hj
local notation "hkU" => originalComplementaryMiddleIndex d N hk
local notation "V" => cyclicComplementaryNativeCurve R WD d N hd huD AD BD hbD
local notation "P" => cyclicComplementaryNativeFirst R WD d N hd huD AD BD hbD
local notation "Q" => cyclicComplementaryNativeSecond R WD d N hd huD AD BD hbD

local notation "F0" => originalCyclicOutgoingFamily R E d N hd hkU
local notation "FS" => originalComplementaryStageSecondFamily R D d N hd hj

local notation "H0" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (F0))
local notation "HS" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (FS))
local notation "b" => Spec.map (CommRingCat.ofHom α)
local notation "ec" => originalComplementaryStageCoefficientGroupIso R D E d N hd hj hk

open OriginalMarkedFamily
local notation "e" => originalComplementaryStageCoefficientCarrierIso R D E d N hd hj hk
local notation "he" => originalComplementaryStageCoefficientCarrierIso_spec R D E d N hd hj hk
local notation "φ" => originalCyclicOutgoingSwapAlgebra R D d (d*N) hd hj E hk

theorem originalComplementaryStageCoefficient_classifier :
    Spec.map (CommRingCat.ofHom (classifierAlgHom R (FS)).toRingHom) =
      b ≫ Spec.map (CommRingCat.ofHom (classifierAlgHom R (F0)).toRingHom) := by
  have hc := ((classifierAlgHom_eq_iff R (FS) ((F0).baseChange α)).2 ⟨e,he⟩).trans
    (classifierAlgHom_baseChange R (F0) φ)
  rw [hc,nativeAlgHomSpec_comp]

theorem originalComplementaryStageCoefficient_projectedFirst :
    (classifierProjectedSection R (FS) (originalComplementaryStageHigherSecond R D d N hd hj)).val =
      b ≫ (classifierProjectedSection R (F0) (originalCyclicOutgoingFirst R E d N hd hkU)).val := by
  have h := congrArg Subtype.val
    (originalComplementaryStageCoefficient_higherFirst R D E d N hd hj hk)
  have hsec : (originalComplementaryStageHigherSecond R D d N hd hj).val ≫ Iso.hom (e) =
      ((F0).family.localMarkedLiftSection b (originalCyclicOutgoingFirst R E d N hd hkU)).val := by
    simpa only [CommGroupSchemeOver.groupObjectIsoSection_val] using! h
  exact (classifierProjectedSection_markedIso R (FS) ((F0).baseChange α) e he _ _ hsec).trans
    (classifierProjectedSection_baseChange R (F0) φ _)

theorem originalComplementaryStageCoefficient_projectedSecond :
    (classifierProjectedSection R (FS) (originalComplementaryStageHigherFirst R D d N hd hj)).val =
      b ≫ (classifierProjectedSection R (F0) (originalCyclicOutgoingSecond R E d N hd hkU)).val := by
  have h := congrArg Subtype.val
    (originalComplementaryStageCoefficient_higherSecond R D E d N hd hj hk)
  have hsec : (originalComplementaryStageHigherFirst R D d N hd hj).val ≫ Iso.hom (e) =
      ((F0).family.localMarkedLiftSection b (originalCyclicOutgoingSecond R E d N hd hkU)).val := by
    simpa only [CommGroupSchemeOver.groupObjectIsoSection_val] using! h
  exact (classifierProjectedSection_markedIso R (FS) ((F0).baseChange α) e he _ _ hsec).trans
    (classifierProjectedSection_baseChange R (F0) φ _)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStageCoefficient_classifier
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStageCoefficient_projectedFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryStageCoefficient_projectedSecond
