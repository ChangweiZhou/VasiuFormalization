import RequestProject.Reuse.RootsOfUnityColimitCommGroup
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace OriginalTypeConsumer
variable (R : Type u) [CommRing R]
open VasiuICM

def rootsUnityDiagramBraided :
    BraidedCategory (ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) :=
  VasiuICM.rootsUnityDiagramBraided R

def rootsUnityPrimePowerDiagramGrpObj (p : ℕ) [NeZero p] :
    GrpObj (rootsUnityPrimePowerUnderlyingDiagram R p) :=
  VasiuICM.rootsUnityPrimePowerDiagramGrpObj R p

theorem rootsUnityPrimePowerDiagram_comm (p : ℕ) [NeZero p] :
    letI := VasiuICM.rootsUnityPrimePowerDiagramGrpObj R p
    IsCommMonObj (rootsUnityPrimePowerUnderlyingDiagram R p) :=
  VasiuICM.rootsUnityPrimePowerDiagram_comm R p

def rootsUnityPrimePowerDiagramCommGroup (p : ℕ) [NeZero p] :
    CommGrp (ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) :=
  VasiuICM.rootsUnityPrimePowerDiagramCommGroup R p

def rootsUnityPrimePowerColimitCommGroup (p : ℕ) [NeZero p] :
    CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) :=
  VasiuICM.rootsUnityPrimePowerColimitCommGroup R p

theorem rootsUnityPrimePowerColimitCommGroup_carrier (p : ℕ) [NeZero p] :
    (rootsUnityPrimePowerColimitCommGroup R p).X =
      rootsUnityPrimePowerUnderlyingColimit R p :=
  VasiuICM.rootsUnityPrimePowerColimitCommGroup_carrier R p

theorem rootsUnityPrimePowerDiagram_one_app (p : ℕ) [NeZero p] (r : ℕ) :
    η[(rootsUnityPrimePowerDiagramCommGroup R p).X].app r =
      η[(rootsUnityCommGroupSheaf R (p ^ r)).X] :=
  VasiuICM.rootsUnityPrimePowerDiagram_one_app R p r

theorem rootsUnityPrimePowerDiagram_mul_app (p : ℕ) [NeZero p] (r : ℕ) :
    μ[(rootsUnityPrimePowerDiagramCommGroup R p).X].app r =
      μ[(rootsUnityCommGroupSheaf R (p ^ r)).X] :=
  VasiuICM.rootsUnityPrimePowerDiagram_mul_app R p r

theorem rootsUnityPrimePowerDiagram_inv_app (p : ℕ) [NeZero p] (r : ℕ) :
    ι[(rootsUnityPrimePowerDiagramCommGroup R p).X].app r =
      ι[(rootsUnityCommGroupSheaf R (p ^ r)).X] :=
  VasiuICM.rootsUnityPrimePowerDiagram_inv_app R p r
end OriginalTypeConsumer
