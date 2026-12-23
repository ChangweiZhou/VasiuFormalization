import RequestProject.Vasiu.OriginalCyclicKernelReindexCoefficientClassifier
import RequestProject.Vasiu.NativeCyclicHigherReindexClassifier
import RequestProject.Vasiu.OriginalMarkedClassifierProjectedCombinations

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original finite kernel reindexing fixes the outgoing coefficient and acts
on its actual higher labels by the companion matrix D B=A D. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R j) (C : drinfeldReductionKernel hij)
  (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d) (hj : j.val = d*(3*N))
local instance kernelWeightedClassifierLevelNeZero : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
local instance kernelWeightedClassifierNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance kernelWeightedClassifierGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
local notation "W" => originalStageNativeCurve R D
local notation "P" => originalStageNativeFirst R D
local notation "Q" => originalStageNativeSecond R D
local notation "A" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hj.symm) (ZMod (d*(3*N)))) C.val
local notation "P'" => CommGroupSchemeOver.matrixFirstSection (projectiveCommGroupScheme W) (𝟙 _) P Q (Units.val (A))
local notation "Q'" => CommGroupSchemeOver.matrixSecondSection (projectiveCommGroupScheme W) (𝟙 _) P Q (Units.val (A))
local notation "hu" => originalStageNative_cyclicUpper_isUnit R D d N hj
local notation "hb" => originalStageNative_cyclicUpper_basis R D d N hj
local notation "hb'" => nativeCyclicHigher_reindexed_basis W d N hd P Q hb (A)
local notation "α" => AlgHom.toRingHom (originalReductionKernelRingMap R hij hthree D C)
local notation "hc" => originalStageNativeCurve_kernelReindex R hij hthree D C
local notation "hP" => originalCyclicKernelReindex_nativeFirst R hij hthree D C d N hd hj
local notation "hQ" => originalCyclicKernelReindex_nativeSecond R hij hthree D C d N hd hj
local notation "M" => originalCyclicOutgoingFamily R D d N hd hj
local notation "L" => nativeCyclicHigherMarkedFamily W d N hd hu P' Q' hb'
local notation "G0" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (M))
local notation "G1" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (L))

open OriginalMarkedFamily
variable (B : Matrix (Fin 2) (Fin 2) (ZMod (d*(3*N))))
variable (hA : (Units.val (Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_mul_right d (3*N)) (ZMod d))
  (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hj.symm) (ZMod (d*(3*N)))) C.val))) 1 0 = 0)
variable (hAB : DrinfeldMatrixIndex.degreeDiagonal d * B =
  (Units.val (Matrix.GeneralLinearGroup.map
    (ZMod.castHom (dvd_of_eq hj.symm) (ZMod (d*(3*N)))) C.val)) *
      DrinfeldMatrixIndex.degreeDiagonal d)
variable (hB : B.map (ZMod.castHom (nativeCyclicHigher_three_dvd d N) (ZMod 3)) = 1)
include hA hAB hB

theorem originalCyclicKernelWeighted_classifier_fixed :
    Spec.map (CommRingCat.ofHom α) ≫
      Spec.map (CommRingCat.ofHom (classifierAlgHom R (M)).toRingHom) =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R (M)).toRingHom) := by
  have hc' := nativeCyclicHigherReindex_classifier R W d N hd hu P Q hb (A) B hA hAB hB
  exact (originalCyclicKernelReindexCoefficient_classifier R hij hthree D C d N hd hj).symm.trans
    (congrArg (fun f => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))) hc').symm

theorem originalCyclicKernelWeighted_projectedFirst :
    Spec.map (CommRingCat.ofHom α) ≫
      (classifierProjectedSection R (M) (originalCyclicOutgoingFirst R D d N hd hj)).val =
    ((universalAbelianScheme R).toCommGroupSchemeOver.matrixFirstSection
      (Spec.map (CommRingCat.ofHom (classifierAlgHom R (M)).toRingHom))
      (classifierProjectedSection R (M) (originalCyclicOutgoingFirst R D d N hd hj))
      (classifierProjectedSection R (M) (originalCyclicOutgoingSecond R D d N hd hj)) B).val := by
  have hr := nativeCyclicHigherReindex_projected_weighted_first R W d N hd hu P Q hb (A) B hA hAB hB
  have hp := classifierProjected_matrixFirst R (M)
    (originalCyclicOutgoingFirst R D d N hd hj) (originalCyclicOutgoingSecond R D d N hd hj) B
  exact (originalCyclicKernelReindexCoefficient_projectedFirst R hij hthree D C d N hd hj).symm.trans
    (hr.symm.trans (congrArg Subtype.val hp))

theorem originalCyclicKernelWeighted_projectedSecond :
    Spec.map (CommRingCat.ofHom α) ≫
      (classifierProjectedSection R (M) (originalCyclicOutgoingSecond R D d N hd hj)).val =
    ((universalAbelianScheme R).toCommGroupSchemeOver.matrixSecondSection
      (Spec.map (CommRingCat.ofHom (classifierAlgHom R (M)).toRingHom))
      (classifierProjectedSection R (M) (originalCyclicOutgoingFirst R D d N hd hj))
      (classifierProjectedSection R (M) (originalCyclicOutgoingSecond R D d N hd hj)) B).val := by
  have hr := nativeCyclicHigherReindex_projected_weighted_second R W d N hd hu P Q hb (A) B hA hAB hB
  have hp := classifierProjected_matrixSecond R (M)
    (originalCyclicOutgoingFirst R D d N hd hj) (originalCyclicOutgoingSecond R D d N hd hj) B
  exact (originalCyclicKernelReindexCoefficient_projectedSecond R hij hthree D C d N hd hj).symm.trans
    (hr.symm.trans (congrArg Subtype.val hp))

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicKernelWeighted_classifier_fixed
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicKernelWeighted_projectedFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicKernelWeighted_projectedSecond
