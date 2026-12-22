import RequestProject.Vasiu.OriginalCyclicComplementarySecondPoint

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
local instance complementaryFinalPointNoetherianD : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance complementaryFinalPointNoetherianE : IsNoetherianRing E.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance complementaryFinalPointGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance complementaryFinalPointGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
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

variable {i : UnitDrinfeldLevel R} (F : OriginalPrescribedDrinfeldAlgebra R i)
variable (hi : i.val=3*N)
local instance complementaryFinalPointGroundF : Algebra R F.carrier := outgoingSourceGroundAlgebra R F

local notation "β" => originalComplementarySecondPointAlgebra R D E d N hd hj hk F hi
local notation "L" => originalComplementaryStageFinalFamily R D d N hd hj

theorem originalComplementaryFinalPoint_spec :
    (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (β))) ≫ originalStageSwapMap R F) ≫ F.baseMap =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R (L)).toRingHom) ∧
    (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (β))) ≫ originalStageSwapMap R F) ≫ F.first.val =
      (classifierProjectedSection R (L) (originalComplementaryStageHigherFirst R D d N hd hj)).val ∧
    (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (β))) ≫ originalStageSwapMap R F) ≫ F.second.val =
      (classifierProjectedSection R (L) (originalComplementaryStageHigherSecond R D d N hd hj)).val := by
  have hc : Spec.map (CommRingCat.ofHom (classifierAlgHom R (FS)).toRingHom) =
      Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (β))) ≫ originalStageCoefficientMap R F :=
    (originalComplementarySecondPoint_coefficient R D E d N hd hj hk F hi).symm.trans
      (congrArg (fun a => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (β))) ≫ a) F.baseMap_eq_spec)
  exact ⟨classifierPoint_swap_coefficient R F (FS) β hc,
    classifierPoint_swap_first R F (FS) β hc _
      (originalComplementarySecondPoint_second R D E d N hd hj hk F hi).symm,
    classifierPoint_swap_second R F (FS) β hc _
      (originalComplementarySecondPoint_first R D E d N hd hj hk F hi).symm⟩

theorem originalComplementaryFinalPoint_fourMaps :
    Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (β))) ≫ originalStageSwapMap R F =
      originalCyclicOutgoingMap R D d (d*N) hd hj E hk ≫ originalStageSwapMap R E ≫
        originalCyclicOutgoingMap R E d N hd hkU F hi ≫ originalStageSwapMap R F := by
  rw [originalComplementarySecondPointAlgebra_spec,originalCyclicOutgoingSwapAlgebra_spec]
  simp only [Category.assoc]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryFinalPoint_spec
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementaryFinalPoint_fourMaps
