import RequestProject.Reuse.RootsOfUnityColimitFiniteKernel
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace OriginalTypeConsumer
open VasiuICM
variable (R : Type u) [CommRing R]

def rootsUnityConstantStageColimitIso (p : ℕ) [NeZero p] (r : ℕ) :
    colimit ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X) ≅
      (rootsUnityCommGroupSheaf R (p ^ r)).X :=
  VasiuICM.rootsUnityConstantStageColimitIso R p r

theorem rootsUnityConstantStageColimitIso_stage (p : ℕ) [NeZero p] (r k : ℕ) :
    colimit.ι ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X) k ≫
        (rootsUnityConstantStageColimitIso R p r).hom = 𝟙 _ :=
  VasiuICM.rootsUnityConstantStageColimitIso_stage R p r k

theorem rootsUnityColimitKernel_inclusion_native (p : ℕ) [NeZero p] (r : ℕ) :
    colim.map (rootsUnityPrimePowerConstantToTail R p r) ≫
        (rootsUnityPrimePowerTailColimitIso R p r).hom =
      (rootsUnityConstantStageColimitIso R p r).hom ≫ rootsUnityPrimePowerColimitι R p r :=
  VasiuICM.rootsUnityColimitKernel_inclusion_native R p r

theorem rootsUnityColimitFiniteKernel_isPullback (p : ℕ) [NeZero p] (r : ℕ) :
    IsPullback (rootsUnityPrimePowerColimitι R p r)
      (toUnit (rootsUnityCommGroupSheaf R (p ^ r)).X)
      ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r))
      η[(rootsUnityPrimePowerColimitCommGroup R p).X] :=
  VasiuICM.rootsUnityColimitFiniteKernel_isPullback R p r

theorem rootsUnityColimitFiniteKernel_existsUnique_lift (p : ℕ) [NeZero p] (r : ℕ)
    (T : Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))
    (a : T ⟶ (rootsUnityPrimePowerColimitCommGroup R p).X)
    (ha : a ≫ ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r)) = 1) :
    ∃! l : T ⟶ (rootsUnityCommGroupSheaf R (p ^ r)).X,
      l ≫ rootsUnityPrimePowerColimitι R p r = a :=
  VasiuICM.rootsUnityColimitFiniteKernel_existsUnique_lift R p r T a ha
end OriginalTypeConsumer
