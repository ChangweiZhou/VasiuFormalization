import RequestProject.Reuse.RootsOfUnityColimitKernelTransport
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace OriginalTypeConsumer
open VasiuICM
variable (R : Type u) [CommRing R]

theorem rootsUnityColimitTailKernel_isPullback (p : ℕ) [NeZero p] (r : ℕ) :
    IsPullback (colim.map (rootsUnityPrimePowerConstantToTail R p r))
      (colim.map (toUnit ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X)))
      (colim.map (rootsUnityTailNativePower R p r))
      (colim.map (rootsUnityTailNativeUnit R p r)) :=
  VasiuICM.rootsUnityColimitTailKernel_isPullback R p r

theorem rootsUnityColimitTailPower_native (p : ℕ) [NeZero p] (r : ℕ) :
    colim.map (rootsUnityTailNativePower R p r) ≫
        (rootsUnityPrimePowerTailColimitIso R p r).hom =
      (rootsUnityPrimePowerTailColimitIso R p r).hom ≫
        (𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r) :=
  VasiuICM.rootsUnityColimitTailPower_native R p r

theorem rootsUnityColimitTailUnit_native (p : ℕ) [NeZero p] (r : ℕ) :
    colim.map (rootsUnityTailNativeUnit R p r) ≫
        (rootsUnityPrimePowerTailColimitIso R p r).hom =
      (rootsUnityNatColimitUnitIso R).hom ≫
        η[(rootsUnityPrimePowerColimitCommGroup R p).X] :=
  VasiuICM.rootsUnityColimitTailUnit_native R p r

theorem rootsUnityColimitTailKernel_terminal (p : ℕ) [NeZero p] (r : ℕ) :
    colim.map (toUnit ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X)) ≫
        (rootsUnityNatColimitUnitIso R).hom =
      toUnit (colimit ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X)) :=
  VasiuICM.rootsUnityColimitTailKernel_terminal R p r
end OriginalTypeConsumer
