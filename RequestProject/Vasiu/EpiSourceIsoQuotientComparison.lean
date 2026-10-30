import RequestProject.Vasiu.EpiMutualFactorizationIso

/-! Abstract descent comparison with different isomorphic sources. Keeping
this cancellation proof abstract avoids unfolding the native quotient geometry. -/
noncomputable section
open CategoryTheory
namespace VasiuICM
universe v u
variable {C : Type u} [Category.{v} C]
variable {X X' Y Y' : C} (q : X ⟶ Y) (q' : X' ⟶ Y') [Epi q] [Epi q']
variable (e : X ≅ X')

theorem exists_iso_of_sourceIso_quotientFactors
    (hf : ∃! f : Y ⟶ Y', q ≫ f = e.hom ≫ q')
    (hg : ∃! g : Y' ⟶ Y, q' ≫ g = e.inv ≫ q) :
    ∃ c : Y ≅ Y', q ≫ c.hom = e.hom ≫ q' ∧ q' ≫ c.inv = e.inv ≫ q := by
  obtain ⟨f,hf,_⟩ := hf
  obtain ⟨g,hg,_⟩ := hg
  letI : Epi (e.hom ≫ q') := inferInstance
  have hgm : (e.hom ≫ q') ≫ g = q := by
    rw [Category.assoc,hg,←Category.assoc,e.hom_inv_id,Category.id_comp]
  exact ⟨(epiMutualFactorizationIso _ _ f g hf hgm).symm,hf,hg⟩

end VasiuICM
#print axioms VasiuICM.exists_iso_of_sourceIso_quotientFactors
