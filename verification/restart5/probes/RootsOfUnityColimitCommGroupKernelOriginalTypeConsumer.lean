import RequestProject.Reuse.RootsOfUnityColimitCommGroupKernel
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj VasiuICM.RootsUnityKernel
namespace OriginalTypeConsumer
open VasiuICM
variable (R : Type u) [CommRing R]

theorem rootsUnityColimitPrimePower_isMonHom (p : ℕ) [NeZero p] (r : ℕ) :
    IsMonHom ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r)) :=
  VasiuICM.rootsUnityColimitPrimePower_isMonHom R p r

def rootsUnityColimitPrimePower (p : ℕ) [NeZero p] (r : ℕ) :
    rootsUnityPrimePowerColimitCommGroup R p ⟶ rootsUnityPrimePowerColimitCommGroup R p :=
  VasiuICM.rootsUnityColimitPrimePower R p r

theorem rootsUnityColimitPrimePower_underlying (p : ℕ) [NeZero p] (r : ℕ) :
    (CommGrp.forget _).map (rootsUnityColimitPrimePower R p r) =
      (𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r) :=
  VasiuICM.rootsUnityColimitPrimePower_underlying R p r

theorem rootsUnityColimitCommGroupKernel_comp_zero (p : ℕ) [NeZero p] (r : ℕ) :
    rootsUnityPrimePowerColimitStage R p r ≫ rootsUnityColimitPrimePower R p r = 0 :=
  VasiuICM.rootsUnityColimitCommGroupKernel_comp_zero R p r

theorem rootsUnityColimitCommGroupKernel_existsUnique_lift (p : ℕ) [NeZero p] (r : ℕ)
    (T : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))))
    (a : T ⟶ rootsUnityPrimePowerColimitCommGroup R p)
    (ha : a ≫ rootsUnityColimitPrimePower R p r = 0) :
    ∃! l : T ⟶ rootsUnityCommGroupSheaf R (p ^ r),
      l ≫ rootsUnityPrimePowerColimitStage R p r = a :=
  VasiuICM.rootsUnityColimitCommGroupKernel_existsUnique_lift R p r T a ha

def rootsUnityColimitCommGroupKernelFork (p : ℕ) [NeZero p] (r : ℕ) :
    KernelFork (rootsUnityColimitPrimePower R p r) :=
  VasiuICM.rootsUnityColimitCommGroupKernelFork R p r

def rootsUnityColimitCommGroupKernelIsLimit (p : ℕ) [NeZero p] (r : ℕ) :
    IsLimit (rootsUnityColimitCommGroupKernelFork R p r) :=
  VasiuICM.rootsUnityColimitCommGroupKernelIsLimit R p r

theorem rootsUnityColimitCommGroupKernelFork_ι (p : ℕ) [NeZero p] (r : ℕ) :
    (rootsUnityColimitCommGroupKernelFork R p r).ι = rootsUnityPrimePowerColimitStage R p r :=
  VasiuICM.rootsUnityColimitCommGroupKernelFork_ι R p r
end OriginalTypeConsumer
