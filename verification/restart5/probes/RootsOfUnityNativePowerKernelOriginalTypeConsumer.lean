import RequestProject.Reuse.RootsOfUnityNativePowerKernel
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace OriginalTypeConsumer
open VasiuICM
variable (R : Type u) [CommRing R]

theorem rootsUnityNativeSheafInclusion_mono {a b : ℕ} [NeZero a] [NeZero b] (h : a ∣ b) :
    Mono ((rootsUnityLeftExactSheafification R).1.map (rootsUnityInclusionOver R h)) :=
  VasiuICM.rootsUnityNativeSheafInclusion_mono R h

theorem rootsUnityNativeSheafPower_comp_inclusion (m n : ℕ) [NeZero m] [NeZero n] :
    (rootsUnityLeftExactSheafification R).1.map (rootsUnityPowerMapOver R m n) ≫
        (rootsUnityLeftExactSheafification R).1.map
          (rootsUnityInclusionOver R (Nat.dvd_mul_left n m)) =
      (𝟙 (rootsUnityCommGroupSheaf R (m * n)).X) ^ m :=
  VasiuICM.rootsUnityNativeSheafPower_comp_inclusion R m n

theorem rootsUnityNativePowerKernel_isPullback (m n : ℕ) [NeZero m] [NeZero n] :
    IsPullback
      ((rootsUnityLeftExactSheafification R).1.map
        (rootsUnityInclusionOver R (Nat.dvd_mul_right m n)))
      (toUnit (rootsUnityCommGroupSheaf R m).X)
      ((𝟙 (rootsUnityCommGroupSheaf R (m * n)).X) ^ m)
      η[(rootsUnityCommGroupSheaf R (m * n)).X] :=
  VasiuICM.rootsUnityNativePowerKernel_isPullback R m n
end OriginalTypeConsumer
