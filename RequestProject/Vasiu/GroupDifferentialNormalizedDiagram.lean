import Mathlib.CategoryTheory.Iso

/-! Transport of a commutative comparison square through specified endpoint
isomorphisms. The actual differential construction supplies all three squares. -/
noncomputable section
open CategoryTheory

namespace VasiuICM
theorem normalized_hom_commutes
    {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {S T N P : C} {S' T' N' P' : D}
    (f : S ⟶ T) (f' : S' ⟶ T') (eS : S' ≅ F.obj S) (eT : T' ≅ F.obj T)
    (cS : S ≅ N) (cT : T ≅ P) (cS' : S' ≅ N') (cT' : T' ≅ P')
    (H : F.obj N ≅ N') (K : F.obj P ≅ P')
    (hw : f' ≫ eT.hom = eS.hom ≫ F.map f)
    (hs : eS.hom ≫ F.map cS.hom ≫ H.hom = cS'.hom)
    (ht : eT.hom ≫ F.map cT.hom ≫ K.hom = cT'.hom) :
    H.hom ≫ cS'.inv ≫ f' ≫ cT'.hom =
      F.map (cS.inv ≫ f ≫ cT.hom) ≫ K.hom := by
  apply (cancel_epi (eS.hom ≫ F.map cS.hom)).1
  calc
    _ = cS'.hom ≫ cS'.inv ≫ f' ≫ cT'.hom := by
      simpa only [Category.assoc] using!
        congrArg (fun k => k ≫ cS'.inv ≫ f' ≫ cT'.hom) hs
    _ = f' ≫ cT'.hom := by simp only [Iso.hom_inv_id_assoc]
    _ = (f' ≫ eT.hom) ≫ F.map cT.hom ≫ K.hom := by
      rw [← ht]; simp only [Category.assoc]
    _ = (eS.hom ≫ F.map f) ≫ F.map cT.hom ≫ K.hom := by rw [hw]
    _ = _ := by
      simp only [F.map_comp, Category.assoc]
      rw [← Category.assoc (F.map cS.hom), ← F.map_comp,
        cS.hom_inv_id, F.map_id, Category.id_comp]

end VasiuICM


#print axioms VasiuICM.normalized_hom_commutes
