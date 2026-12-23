import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeKernelMatrixReadbacks
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeCyclicInput
import RequestProject.Vasiu.DrinfeldMatrixSectionResidueReadback
import RequestProject.Vasiu.NativeCyclicHigherUpperTriangularComparison

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Align the original kernel action at j with the degree-normalized matrix
ring Z/(d*3N), using an actual residue map and no cast of the chosen algebra. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R j) (C : drinfeldReductionKernel hij)
  (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d) (hj : j.val = d*(3*N))
local instance kernelReindexInputLevelNeZero : NeZero j.val :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide) j.two_le)⟩
local instance kernelReindexInputNoetherian : IsNoetherianRing D.carrier :=
  originalPrescribedDrinfeldAlgebra_isNoetherian R D
local instance kernelReindexInputSeparated : IsSeparated (projectiveCommGroupScheme (originalStageNativeCurve R D)).hom := by
  letI : IsProper (structureMorphism (originalStageNativeCurve R D)) :=
    structureMorphism_isProper (originalStageNativeCurve R D)
  change IsSeparated (structureMorphism (originalStageNativeCurve R D))
  infer_instance
local notation "W" => originalStageNativeCurve R D
local notation "P" => originalStageNativeFirst R D
local notation "Q" => originalStageNativeSecond R D
local notation "A" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hj.symm) (ZMod (d*(3*N)))) C.val

include hd hj in
theorem originalCyclicKernelReindex_nativeFirst :
    originalStageNativeKernelCoefficientSection R hij hthree D C D.first =
      (projectiveCommGroupScheme W).matrixFirstSection (𝟙 _) P Q (Units.val (A)) := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hn : 2 ≤ d*(3*N) := by nlinarith
  have ht := (originalStageNative_cyclicUpper_basis R D d N hj).generators_pow_eq_one
    (projectiveCommGroupScheme W) (𝟙 _) hn
  exact (originalStageNativeKernelCoefficientSection_matrixFirst R hij hthree D C).trans
    ((projectiveCommGroupScheme W).matrixFirstSection_residue_readback (𝟙 _)
      (dvd_of_eq hj.symm) P Q ht.1 ht.2 C.val.val)

include hd hj in
theorem originalCyclicKernelReindex_nativeSecond :
    originalStageNativeKernelCoefficientSection R hij hthree D C D.second =
      (projectiveCommGroupScheme W).matrixSecondSection (𝟙 _) P Q (Units.val (A)) := by
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hn : 2 ≤ d*(3*N) := by nlinarith
  have ht := (originalStageNative_cyclicUpper_basis R D d N hj).generators_pow_eq_one
    (projectiveCommGroupScheme W) (𝟙 _) hn
  exact (originalStageNativeKernelCoefficientSection_matrixSecond R hij hthree D C).trans
    ((projectiveCommGroupScheme W).matrixSecondSection_residue_readback (𝟙 _)
      (dvd_of_eq hj.symm) P Q ht.1 ht.2 C.val.val)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicKernelReindex_nativeFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCyclicKernelReindex_nativeSecond
