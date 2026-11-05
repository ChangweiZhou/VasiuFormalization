import RequestProject.Reuse.RootsOfUnityTailNativePowerKernel
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace OriginalTypeConsumer
open VasiuICM
variable (R : Type u) [CommRing R]

theorem rootsUnityTailNativePowerKernel_component (p : ℕ) [NeZero p] (r k : ℕ) :
    IsPullback ((rootsUnityPrimePowerConstantToTail R p r).app k)
      (toUnit (rootsUnityCommGroupSheaf R (p ^ r)).X)
      ((𝟙 (rootsUnityCommGroupSheaf R (p ^ (r + k))).X) ^ (p ^ r))
      η[(rootsUnityCommGroupSheaf R (p ^ (r + k))).X] :=
  VasiuICM.rootsUnityTailNativePowerKernel_component R p r k

def rootsUnityTailNativePower (p : ℕ) [NeZero p] (r : ℕ) :
    rootsUnityPrimePowerTailDiagram R p r ⟶ rootsUnityPrimePowerTailDiagram R p r :=
  VasiuICM.rootsUnityTailNativePower R p r

theorem rootsUnityTailNativePower_app (p : ℕ) [NeZero p] (r k : ℕ) :
    (rootsUnityTailNativePower R p r).app k =
      (𝟙 (rootsUnityCommGroupSheaf R (p ^ (r + k))).X) ^ (p ^ r) :=
  VasiuICM.rootsUnityTailNativePower_app R p r k

theorem rootsUnityTailNativePower_component_isPullback (p : ℕ) [NeZero p] (r k : ℕ) :
    IsPullback ((rootsUnityPrimePowerConstantToTail R p r).app k)
      (toUnit (rootsUnityCommGroupSheaf R (p ^ r)).X)
      ((rootsUnityTailNativePower R p r).app k)
      η[(rootsUnityCommGroupSheaf R (p ^ (r + k))).X] :=
  VasiuICM.rootsUnityTailNativePower_component_isPullback R p r k
end OriginalTypeConsumer
