import RequestProject.Vasiu.OriginalCyclicComplementaryStageCoefficientClassifier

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
local instance complementaryPointNoetherianD : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance complementaryPointNoetherianE : IsNoetherianRing E.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance complementaryPointGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance complementaryPointGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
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
local instance complementaryPointGroundF : Algebra R F.carrier := outgoingSourceGroundAlgebra R F

def originalComplementarySecondPointAlgebra : F.carrier →ₐ[R] D.carrier :=
  AlgHom.comp (φ) (originalCyclicOutgoingAlgebra R E d N hd hkU F hi)

theorem originalComplementarySecondPointAlgebra_spec :
    Spec.map (CommRingCat.ofHom (originalComplementarySecondPointAlgebra R D E d N hd hj hk F hi).toRingHom) =
      b ≫ originalCyclicOutgoingMap R E d N hd hkU F hi := by
  rw [originalComplementarySecondPointAlgebra,nativeAlgHomSpec_comp,originalCyclicOutgoingAlgebra_spec]

local notation "β" => originalComplementarySecondPointAlgebra R D E d N hd hj hk F hi

theorem originalComplementarySecondPoint_coefficient :
    Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (β))) ≫ F.baseMap =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R (FS)).toRingHom) := by
  rw [originalComplementarySecondPointAlgebra_spec,Category.assoc,
    (originalCyclicOutgoingMap_spec R E d N hd hkU F hi).1]
  exact (originalComplementaryStageCoefficient_classifier R D E d N hd hj hk).symm

theorem originalComplementarySecondPoint_first :
    Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (β))) ≫ F.first.val =
      (classifierProjectedSection R (FS) (originalComplementaryStageHigherSecond R D d N hd hj)).val := by
  rw [originalComplementarySecondPointAlgebra_spec,Category.assoc,
    (originalCyclicOutgoingMap_spec R E d N hd hkU F hi).2.1]
  exact (originalComplementaryStageCoefficient_projectedFirst R D E d N hd hj hk).symm

theorem originalComplementarySecondPoint_second :
    Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (β))) ≫ F.second.val =
      (classifierProjectedSection R (FS) (originalComplementaryStageHigherFirst R D d N hd hj)).val := by
  rw [originalComplementarySecondPointAlgebra_spec,Category.assoc,
    (originalCyclicOutgoingMap_spec R E d N hd hkU F hi).2.2]
  exact (originalComplementaryStageCoefficient_projectedSecond R D E d N hd hj hk).symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementarySecondPoint_coefficient
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementarySecondPoint_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalComplementarySecondPoint_second
