import RequestProject.Reuse.RootsOfUnityColimitStageMono
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
namespace OriginalTypeConsumer
open VasiuICM
variable (R : Type u) [CommRing R]

theorem rootsUnityPrimePowerConstantToTail_app_mono (p : ℕ) [NeZero p] (r k : ℕ) :
    Mono ((rootsUnityPrimePowerConstantToTail R p r).app k) :=
  VasiuICM.rootsUnityPrimePowerConstantToTail_app_mono R p r k

theorem rootsUnityPrimePowerConstantToTail_mono (p : ℕ) [NeZero p] (r : ℕ) :
    Mono (rootsUnityPrimePowerConstantToTail R p r) :=
  VasiuICM.rootsUnityPrimePowerConstantToTail_mono R p r

theorem rootsUnityPrimePowerConstantToTail_colim_mono (p : ℕ) [NeZero p] (r : ℕ) :
    Mono (colim.map (rootsUnityPrimePowerConstantToTail R p r)) :=
  VasiuICM.rootsUnityPrimePowerConstantToTail_colim_mono R p r

theorem rootsUnityPrimePowerConstantStage_ι_retraction (p : ℕ) [NeZero p] (r k : ℕ) :
    colimit.ι ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X) k ≫
        colimit.desc ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X)
          (constCocone ℕ (rootsUnityCommGroupSheaf R (p ^ r)).X) = 𝟙 _ :=
  VasiuICM.rootsUnityPrimePowerConstantStage_ι_retraction R p r k

theorem rootsUnityPrimePowerColimitι_mono (p : ℕ) [NeZero p] (r : ℕ) :
    Mono (rootsUnityPrimePowerColimitι R p r) :=
  VasiuICM.rootsUnityPrimePowerColimitι_mono R p r

theorem rootsUnityPrimePowerColimitStage_mono (p : ℕ) [NeZero p] (r : ℕ) :
    Mono (rootsUnityPrimePowerColimitStage R p r) :=
  VasiuICM.rootsUnityPrimePowerColimitStage_mono R p r
end OriginalTypeConsumer
