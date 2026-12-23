import RequestProject.Vasiu.OriginalCyclicKernelReindexCoefficientHigher
import RequestProject.Vasiu.OriginalCyclicKernelGroundMap
import RequestProject.Vasiu.OriginalMarkedClassifierProjectionBaseChange
import RequestProject.Vasiu.OriginalMarkedClassifierIsoProjection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual kernel coefficient comparison gives chosen classifier and
projected-label naturality over the original composed ground algebra. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R j) (C : drinfeldReductionKernel hij)
  (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d) (hj : j.val = d*(3*N))
local instance kernelCoefficientClassifierLevelNeZero : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
local instance kernelCoefficientClassifierNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance kernelCoefficientClassifierGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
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
local notation "ιc" => originalCyclicKernelReindexCoefficientCarrierIso R hij hthree D C d N hd hj
local notation "hιc" => originalCyclicKernelReindexCoefficientCarrierIso_marked R hij hthree D C d N hd hj
local notation "φ" => originalCyclicKernelGroundMap R hij hthree D C

theorem originalCyclicKernelReindexCoefficient_classifier :
    Spec.map (CommRingCat.ofHom (classifierAlgHom R (L)).toRingHom) =
      Spec.map (CommRingCat.ofHom α) ≫
        Spec.map (CommRingCat.ofHom (classifierAlgHom R (M)).toRingHom) := by
  have hc' := ((classifierAlgHom_eq_iff R (L) ((M).baseChange α)).2 ⟨ιc, hιc⟩).trans
    (classifierAlgHom_baseChange R (M) φ)
  rw [hc', nativeAlgHomSpec_comp]
  rfl

theorem originalCyclicKernelReindexCoefficient_projectedFirst :
    (classifierProjectedSection R (L)
      (nativeCyclicHigherMarkedFirst W d N hd hu P' Q' hb')).val =
      Spec.map (CommRingCat.ofHom α) ≫
        (classifierProjectedSection R (M) (originalCyclicOutgoingFirst R D d N hd hj)).val := by
  have hsec := originalCyclicKernelReindexCoefficient_higherFirst R hij hthree D C d N hd hj
  exact (classifierProjectedSection_markedIso R (L) ((M).baseChange α) ιc hιc _ _ hsec).trans
    (classifierProjectedSection_baseChange R (M) φ _)

theorem originalCyclicKernelReindexCoefficient_projectedSecond :
    (classifierProjectedSection R (L)
      (nativeCyclicHigherMarkedSecond W d N hd hu P' Q' hb')).val =
      Spec.map (CommRingCat.ofHom α) ≫
        (classifierProjectedSection R (M) (originalCyclicOutgoingSecond R D d N hd hj)).val := by
  have hsec := originalCyclicKernelReindexCoefficient_higherSecond R hij hthree D C d N hd hj
  exact (classifierProjectedSection_markedIso R (L) ((M).baseChange α) ιc hιc _ _ hsec).trans
    (classifierProjectedSection_baseChange R (M) φ _)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicKernelReindexCoefficient_classifier
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicKernelReindexCoefficient_projectedFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicKernelReindexCoefficient_projectedSecond
