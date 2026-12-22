import RequestProject.Vasiu.OriginalDifferentialAffineH1
import RequestProject.Vasiu.MayerVietorisSectionExact
import Mathlib.Topology.Sheaves.MayerVietoris

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The original differential sheaf on an actual two-affine cover: every native
H'1 class is a literal overlap class, whose kernel is first-minus-second restrictions.
The union is transported to the original top open by the supplied cover equality. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
variable {K : Type u} [CommRing K] {X : Scheme.{u}}
local instance : HasExt.{u} (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  abelianSheaf_hasExt X.toTopCat

private theorem H1_cast_eq_zero_iff
    (F : Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u})
    {U V : X.Opens} (h : U = V) (z : F.H' 1 U) :
    cast (congrArg (fun W => ↥(F.H' 1 W)) h) z = 0 ↔ z = 0 := by
  subst V
  rfl

def originalDifferentialMayerVietorisClass (f : X ⟶ Spec (.of K))
    (U V : X.Opens) (hcover : U ⊔ V = ⊤) (c : Γ(f.kaehler,U ⊓ V)) :
    ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj f.kaehler).H' 1 ⊤ :=
  cast (congrArg (fun W => ↥(((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj f.kaehler).H' 1 W)) hcover)
    (mayerVietorisSectionClass (_root_.Opens.mayerVietorisSquare U V)
      ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj f.kaehler) c)

theorem originalDifferentialMayerVietorisClass_surjective
    (f : X ⟶ Spec (.of K)) (U V : X.Opens) (hcover : U ⊔ V = ⊤)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    Function.Surjective (originalDifferentialMayerVietorisClass f U V hcover) := by
  let F := (SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj f.kaehler
  letI : Subsingleton (F.H' 1 U) := originalDifferential_affineH1_subsingleton f hU
  letI : Subsingleton (F.H' 1 V) := originalDifferential_affineH1_subsingleton f hV
  letI : Subsingleton (F.H' 1 (_root_.Opens.mayerVietorisSquare U V).X₂) :=
    originalDifferential_affineH1_subsingleton f hU
  letI : Subsingleton (F.H' 1 (_root_.Opens.mayerVietorisSquare U V).X₃) :=
    originalDifferential_affineH1_subsingleton f hV
  have hs := mayerVietorisSectionClass_surjective (_root_.Opens.mayerVietorisSquare U V) F
  exact (Equiv.cast (congrArg (fun W => ↥(F.H' 1 W)) hcover)).surjective.comp hs

theorem originalDifferentialMayerVietorisClass_eq_zero_iff
    (f : X ⟶ Spec (.of K)) (U V : X.Opens) (hcover : U ⊔ V = ⊤)
    (c : Γ(f.kaehler,U ⊓ V)) :
    originalDifferentialMayerVietorisClass f U V hcover c = 0 ↔
      ∃ (a : Γ(f.kaehler,U)) (b : Γ(f.kaehler,V)),
        f.kaehler.presheaf.map (homOfLE inf_le_left).op a -
          f.kaehler.presheaf.map (homOfLE inf_le_right).op b = c := by
  exact (H1_cast_eq_zero_iff
    ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj f.kaehler) hcover
    (mayerVietorisSectionClass (_root_.Opens.mayerVietorisSquare U V)
      ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj f.kaehler) c)).trans
    (mayerVietorisSectionClass_eq_zero_iff (_root_.Opens.mayerVietorisSquare U V)
      ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj f.kaehler) c)
end VasiuICM
#print axioms VasiuICM.originalDifferentialMayerVietorisClass_surjective
#print axioms VasiuICM.originalDifferentialMayerVietorisClass_eq_zero_iff
