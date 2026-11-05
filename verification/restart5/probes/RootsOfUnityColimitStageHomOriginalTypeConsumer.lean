import RequestProject.Reuse.RootsOfUnityColimitStageHom
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace OriginalTypeConsumer
open VasiuICM
variable (R : Type u) [CommRing R]

theorem rootsUnityPrimePowerColimitι_isMonHom (p : ℕ) [NeZero p] (r : ℕ) :
    IsMonHom (show (rootsUnityCommGroupSheaf R (p ^ r)).X ⟶
      (rootsUnityPrimePowerColimitCommGroup R p).X from rootsUnityPrimePowerColimitι R p r) :=
  VasiuICM.rootsUnityPrimePowerColimitι_isMonHom R p r

def rootsUnityPrimePowerColimitStage (p : ℕ) [NeZero p] (r : ℕ) :
    rootsUnityCommGroupSheaf R (p ^ r) ⟶ rootsUnityPrimePowerColimitCommGroup R p :=
  VasiuICM.rootsUnityPrimePowerColimitStage R p r

theorem rootsUnityPrimePowerColimitStage_underlying (p : ℕ) [NeZero p] (r : ℕ) :
    (CommGrp.forget _).map (rootsUnityPrimePowerColimitStage R p r) =
      rootsUnityPrimePowerColimitι R p r :=
  VasiuICM.rootsUnityPrimePowerColimitStage_underlying R p r

theorem rootsUnityPrimePowerColimitStage_naturality (p : ℕ) [NeZero p]
    {r s : ℕ} (f : r ⟶ s) :
    (rootsUnityPrimePowerSheafDiagram R p).map f ≫ rootsUnityPrimePowerColimitStage R p s =
      rootsUnityPrimePowerColimitStage R p r :=
  VasiuICM.rootsUnityPrimePowerColimitStage_naturality R p f

def rootsUnityPrimePowerCommGroupCocone (p : ℕ) [NeZero p] :
    Cocone (rootsUnityPrimePowerSheafDiagram R p) :=
  VasiuICM.rootsUnityPrimePowerCommGroupCocone R p
end OriginalTypeConsumer
