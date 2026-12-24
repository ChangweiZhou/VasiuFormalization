/- Rebuilt from narrow durable donor source in ChangweiZhou/arithmetic-cohomology,
commit 03b36f2e8cb87677f89b0db236195dbfa1380832. Exact paths and Git blobs
are retained in the companion provenance JSON. Donor files have no separate
copyright header; no copyright attribution has been removed. -/
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! Reconstruction from the durable ExactPushforward donor.
Only module-to-abelian-sheaf right exactness is extracted; no geometric
pushforward exactness is claimed. See adjacent provenance JSON. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
/-- Forgetting module structures from sheaves preserves finite colimits. The proof uses
the actual presheaf colimits and actual module sheafification, not an assumed exactness. -/
theorem moduleForget_preservesFiniteColimits (X : Scheme.{u}) :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf) := by
  haveI : HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
    HasSheafify.isRightAdjoint
  let R := X.ringCatSheaf
  let L := PresheafOfModules.sheafification.{u} (𝟙 R.obj)
  let I := SheafOfModules.forget.{u} R
  let U := SheafOfModules.toSheaf.{u} R
  let adj : L ⊣ I := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)
  haveI : IsIso adj.counit := Adjunction.counit_isIso_of_R_fully_faithful adj
  haveI : PreservesFiniteColimits (L ⋙ U) := by
    change PreservesFiniteColimits
      (PresheafOfModules.toPresheaf R.val ⋙ presheafToSheaf _ AddCommGrpCat.{u})
    infer_instance
  refine ⟨fun J _ _ => ⟨fun {K} => ?_⟩⟩
  haveI : PreservesColimit ((K ⋙ I) ⋙ L) U :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves L (colimit.isColimit (K ⋙ I)))
      (isColimitOfPreserves (L ⋙ U) (colimit.isColimit (K ⋙ I)))
  exact preservesColimit_of_iso_diagram U
    (Functor.associator K I L ≪≫
      Functor.isoWhiskerLeft K (asIso adj.counit) ≪≫
      K.rightUnitor)


end VasiuICM

