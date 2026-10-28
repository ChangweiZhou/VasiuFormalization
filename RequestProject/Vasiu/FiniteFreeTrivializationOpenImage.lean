import RequestProject.Vasiu.AffineBasisSheafTrivialization

/-! Transfer an actual finite free trivialization through an open chart to
its literal image open, preserving the exact finite index. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

def restrictionImageTrivialization {X Y : Scheme.{u}} (k : X ⟶ Y) [IsOpenImmersion k]
    (M : Y.Modules) (N : X.Modules) (E : M.restrict k ≅ N)
    (W : X.Opens) (ι : Type u)
    (eW : N.restrict W.ι ≅ SheafOfModules.free (R := W.toScheme.ringCatSheaf) ι) :
    M.restrict (k ''ᵁ W).ι ≅
      SheafOfModules.free (R := (k ''ᵁ W).toScheme.ringCatSheaf) ι := by
  let e : M.restrict (W.ι ≫ k) ≅
      SheafOfModules.free (R := W.toScheme.ringCatSheaf) ι :=
    (restrictFunctorComp W.ι k).app M ≪≫ (restrictFunctor W.ι).mapIso E ≪≫ eW
  have hcomp : (k.isoImage W).inv ≫ (W.ι ≫ k) = (k ''ᵁ W).ι :=
    k.isoImage_inv_ι W
  exact ((restrictFunctorCongr hcomp).app M).symm ≪≫
    (restrictFunctorComp (k.isoImage W).inv (W.ι ≫ k)).app M ≪≫
    restrictIsoFree (k.isoImage W).inv (M.restrict (W.ι ≫ k)) e

end VasiuICM
#print axioms VasiuICM.restrictionImageTrivialization
