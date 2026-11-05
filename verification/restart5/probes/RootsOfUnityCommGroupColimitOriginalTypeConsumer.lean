import RequestProject.Reuse.RootsOfUnityCommGroupColimit
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace OriginalTypeConsumer
open VasiuICM
variable (R : Type u) [CommRing R]

def rootsUnityCommGroupColimitUnderlyingDesc (p : ℕ) [NeZero p]
    (c : Cocone (rootsUnityPrimePowerSheafDiagram R p)) :
    (rootsUnityPrimePowerColimitCommGroup R p).X ⟶ c.pt.X :=
  VasiuICM.rootsUnityCommGroupColimitUnderlyingDesc R p c

theorem rootsUnityCommGroupColimitUnderlyingDesc_fac (p : ℕ) [NeZero p]
    (c : Cocone (rootsUnityPrimePowerSheafDiagram R p)) (r : ℕ) :
    rootsUnityPrimePowerColimitι R p r ≫ rootsUnityCommGroupColimitUnderlyingDesc R p c =
      (CommGrp.forget _).map (c.ι.app r) :=
  VasiuICM.rootsUnityCommGroupColimitUnderlyingDesc_fac R p c r

theorem rootsUnityCommGroupColimitUnderlyingDesc_isMonHom (p : ℕ) [NeZero p]
    (c : Cocone (rootsUnityPrimePowerSheafDiagram R p)) :
    IsMonHom (rootsUnityCommGroupColimitUnderlyingDesc R p c) :=
  VasiuICM.rootsUnityCommGroupColimitUnderlyingDesc_isMonHom R p c

def rootsUnityCommGroupColimitDesc (p : ℕ) [NeZero p]
    (c : Cocone (rootsUnityPrimePowerSheafDiagram R p)) :
    rootsUnityPrimePowerColimitCommGroup R p ⟶ c.pt :=
  VasiuICM.rootsUnityCommGroupColimitDesc R p c

theorem rootsUnityCommGroupColimitDesc_underlying (p : ℕ) [NeZero p]
    (c : Cocone (rootsUnityPrimePowerSheafDiagram R p)) :
    (CommGrp.forget _).map (rootsUnityCommGroupColimitDesc R p c) =
      rootsUnityCommGroupColimitUnderlyingDesc R p c :=
  VasiuICM.rootsUnityCommGroupColimitDesc_underlying R p c

def rootsUnityPrimePowerCommGroupIsColimit (p : ℕ) [NeZero p] :
    IsColimit (rootsUnityPrimePowerCommGroupCocone R p) :=
  VasiuICM.rootsUnityPrimePowerCommGroupIsColimit R p
end OriginalTypeConsumer
