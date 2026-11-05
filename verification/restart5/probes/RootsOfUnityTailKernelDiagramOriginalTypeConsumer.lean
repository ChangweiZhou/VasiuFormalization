import RequestProject.Reuse.RootsOfUnityTailKernelDiagram
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace OriginalTypeConsumer
open VasiuICM
variable (R : Type u) [CommRing R]

def rootsUnityTailNativeUnit (p : ℕ) [NeZero p] (r : ℕ) :
    𝟙_ (ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) ⟶
      rootsUnityPrimePowerTailDiagram R p r :=
  VasiuICM.rootsUnityTailNativeUnit R p r

theorem rootsUnityTailNativeUnit_app (p : ℕ) [NeZero p] (r k : ℕ) :
    (rootsUnityTailNativeUnit R p r).app k =
      η[(rootsUnityCommGroupSheaf R (p ^ (r + k))).X] :=
  VasiuICM.rootsUnityTailNativeUnit_app R p r k

theorem rootsUnityTailKernel_toUnit_app (p : ℕ) [NeZero p] (r k : ℕ) :
    (toUnit ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X)).app k =
      toUnit (rootsUnityCommGroupSheaf R (p ^ r)).X :=
  VasiuICM.rootsUnityTailKernel_toUnit_app R p r k

theorem rootsUnityTailKernel_square (p : ℕ) [NeZero p] (r : ℕ) :
    rootsUnityPrimePowerConstantToTail R p r ≫ rootsUnityTailNativePower R p r =
      toUnit ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X) ≫
        rootsUnityTailNativeUnit R p r :=
  VasiuICM.rootsUnityTailKernel_square R p r

theorem rootsUnityTailKernel_isPullback (p : ℕ) [NeZero p] (r : ℕ) :
    IsPullback (rootsUnityPrimePowerConstantToTail R p r)
      (toUnit ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X))
      (rootsUnityTailNativePower R p r) (rootsUnityTailNativeUnit R p r) :=
  VasiuICM.rootsUnityTailKernel_isPullback R p r
end OriginalTypeConsumer
