import RequestProject.Vasiu.OriginalCyclicNestedStageCoefficientClassifier
import RequestProject.Vasiu.OriginalCyclicNestedStageDirectReadbacks
import RequestProject.Vasiu.OriginalPrescribedDrinfeldPointsExt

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
local instance nestedFiniteNoetherianD : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance nestedFiniteNoetherianE : IsNoetherianRing E.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R E
local instance nestedFiniteGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local instance nestedFiniteGroundE : Algebra R E.carrier := outgoingSourceGroundAlgebra R E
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

variable {i : UnitDrinfeldLevel R} (F : OriginalPrescribedDrinfeldAlgebra R i)
variable (hi : i.val=3*N)
local notation "hp" => cyclicNestedDegree_product_bound e d he hd
local notation "hjP" => originalNestedProductIndex e d N hj
local notation "L" => originalCyclicOutgoingFamily R D (e*d) N hp hjP

theorem originalCyclicNested_finiteProduct :
    originalCyclicOutgoingMap R D e (d*N) he hj E hk ≫
      originalCyclicOutgoingMap R E d N hd hkU F hi =
    originalCyclicOutgoingMap R D (e*d) N hp hjP F hi := by
  rw [← originalCyclicOutgoingAlgebra_spec R D e (d*N) he hj E hk]
  have hs₀ : (b ≫ originalCyclicOutgoingMap R E d N hd hkU F hi) ≫ F.baseMap =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R (FS)).toRingHom) := by
    rw [Category.assoc,(originalCyclicOutgoingMap_spec R E d N hd hkU F hi).1]
    exact (originalNestedStageCoefficient_classifier R D E e d N he hd hj hk).symm
  have hs₁ : (b ≫ originalCyclicOutgoingMap R E d N hd hkU F hi) ≫ F.first.val =
      (classifierProjectedSection R (FS) (originalNestedStageHigherFirst R D e d N he hd hj)).val := by
    rw [Category.assoc,(originalCyclicOutgoingMap_spec R E d N hd hkU F hi).2.1]
    exact (originalNestedStageCoefficient_projectedFirst R D E e d N he hd hj hk).symm
  have hs₂ : (b ≫ originalCyclicOutgoingMap R E d N hd hkU F hi) ≫ F.second.val =
      (classifierProjectedSection R (FS) (originalNestedStageHigherSecond R D e d N he hd hj)).val := by
    rw [Category.assoc,(originalCyclicOutgoingMap_spec R E d N hd hkU F hi).2.2]
    exact (originalNestedStageCoefficient_projectedSecond R D E e d N he hd hj hk).symm
  have ht := originalCyclicOutgoingMap_spec R D (e*d) N hp hjP F hi
  have hbase := ht.1.trans (congrArg
    (fun c : CoordinateRing R →ₐ[R] D.carrier => Spec.map (CommRingCat.ofHom c.toRingHom))
    (originalNestedStage_direct_classifier R D e d N he hd hj).symm)
  letI : Algebra (CoordinateRing R) D.carrier := (classifierAlgHom R (FS)).toRingHom.toAlgebra
  apply F.points_ext (b ≫ originalCyclicOutgoingMap R E d N hd hkU F hi)
    (originalCyclicOutgoingMap R D (e*d) N hp hjP F hi)
  · exact hs₀
  · exact hbase
  · exact hs₁.trans ((originalNestedStage_direct_projectedFirst R D e d N he hd hj).trans ht.2.1.symm)
  · exact hs₂.trans ((originalNestedStage_direct_projectedSecond R D e d N he hd hj).trans ht.2.2.symm)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicNested_finiteProduct
