import Mathlib.CategoryTheory.EpiMono
import Mathlib.CategoryTheory.Iso

/-! Generator-only quotient descent is preserved by an actual target iso. -/
noncomputable section
universe u v
open CategoryTheory
namespace VasiuICM
variable {C : Type u} [Category.{v} C] {X Y Y' : C}

theorem generatorDescent_postIso (q : X ⟶ Y) [Epi q] (e : Y ≅ Y') (a : X ⟶ X)
    (hq : ∀ {Z : C} (f : X ⟶ Z), a ≫ f = f → ∃! h : Y ⟶ Z, q ≫ h = f)
    {Z : C} (f : X ⟶ Z) (hf : a ≫ f = f) :
    ∃! h : Y' ⟶ Z, (q ≫ e.hom) ≫ h = f := by
  obtain ⟨g,hg,_⟩ := hq f hf
  refine ⟨e.inv ≫ g,?_,?_⟩
  · simpa only [Category.assoc,Iso.hom_inv_id_assoc] using! hg
  · intro h hh
    apply (cancel_epi (q ≫ e.hom)).mp
    simpa only [Category.assoc,Iso.hom_inv_id_assoc,hg] using! hh

end VasiuICM
#print axioms VasiuICM.generatorDescent_postIso
