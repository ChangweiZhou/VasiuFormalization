import RequestProject.Reuse.RootsOfUnityColimitTailComparison
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
namespace OriginalTypeConsumer
open VasiuICM
variable (R : Type u) [CommRing R]

def rootsUnityNatTail (r : ℕ) : ℕ ⥤ ℕ :=
  VasiuICM.rootsUnityNatTail r

def rootsUnityNatTail_final (r : ℕ) : (rootsUnityNatTail r).Final :=
  VasiuICM.rootsUnityNatTail_final r

def rootsUnityPrimePowerTailDiagram (p : ℕ) [NeZero p] (r : ℕ) :
    ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)) :=
  VasiuICM.rootsUnityPrimePowerTailDiagram R p r

def rootsUnityPrimePowerTailColimitIso (p : ℕ) [NeZero p] (r : ℕ) :
    colimit (rootsUnityPrimePowerTailDiagram R p r) ≅
      rootsUnityPrimePowerUnderlyingColimit R p :=
  VasiuICM.rootsUnityPrimePowerTailColimitIso R p r

theorem rootsUnityPrimePowerTailColimitIso_stage (p : ℕ) [NeZero p] (r k : ℕ) :
    colimit.ι (rootsUnityPrimePowerTailDiagram R p r) k ≫
        (rootsUnityPrimePowerTailColimitIso R p r).hom =
      rootsUnityPrimePowerColimitι R p (r + k) :=
  VasiuICM.rootsUnityPrimePowerTailColimitIso_stage R p r k

theorem rootsUnityPrimePowerTailColimitIso_inv_stage (p : ℕ) [NeZero p] (r k : ℕ) :
    rootsUnityPrimePowerColimitι R p (r + k) ≫
        (rootsUnityPrimePowerTailColimitIso R p r).inv =
      colimit.ι (rootsUnityPrimePowerTailDiagram R p r) k :=
  VasiuICM.rootsUnityPrimePowerTailColimitIso_inv_stage R p r k

def rootsUnityPrimePowerConstantToTail (p : ℕ) [NeZero p] (r : ℕ) :
    (Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X ⟶
      rootsUnityPrimePowerTailDiagram R p r :=
  VasiuICM.rootsUnityPrimePowerConstantToTail R p r

theorem rootsUnityPrimePowerConstantToTail_app (p : ℕ) [NeZero p] (r k : ℕ) :
    (rootsUnityPrimePowerConstantToTail R p r).app k =
      (rootsUnityLeftExactSheafification R).1.map
        (rootsUnityInclusionOver R (Nat.pow_dvd_pow p (Nat.le_add_right r k))) :=
  VasiuICM.rootsUnityPrimePowerConstantToTail_app R p r k

theorem rootsUnityPrimePowerConstantToTail_colimit_stage (p : ℕ) [NeZero p] (r k : ℕ) :
    colimit.ι ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X) k ≫
        colim.map (rootsUnityPrimePowerConstantToTail R p r) ≫
        (rootsUnityPrimePowerTailColimitIso R p r).hom =
      rootsUnityPrimePowerColimitι R p r :=
  VasiuICM.rootsUnityPrimePowerConstantToTail_colimit_stage R p r k
end OriginalTypeConsumer
