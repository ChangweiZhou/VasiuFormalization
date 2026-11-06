import RequestProject.Reuse.CategoricalDependentIterationAddition
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uC vC
variable (C : Type uC) [Category.{vC} C] (F : C ⥤ C)
def dependentEndofunctorIterateTripleBlockIso (m n : ℕ) (X : C) :
  (dependentEndofunctorIterate C F ((m+m)+n)).obj X ≅ (dependentEndofunctorIterate C F n).obj ((dependentEndofunctorIterate C F m).obj ((dependentEndofunctorIterate C F m).obj X)) :=
  ((dependentEndofunctorIterateAddIso C F (m+m) n).app X) ≪≫ (dependentEndofunctorIterate C F n).mapIso ((dependentEndofunctorIterateAddIso C F m m).app X)

theorem dependentEndofunctorIterateTripleBlockIso_hom (m n : ℕ) (X : C) :
  (dependentEndofunctorIterateTripleBlockIso C F m n X).hom = (dependentEndofunctorIterateAddIso C F (m+m) n).hom.app X ≫ (dependentEndofunctorIterate C F n).map ((dependentEndofunctorIterateAddIso C F m m).hom.app X) := by
  rfl

theorem dependentNatTransIterate_tripleBlock_app (η : 𝟭 C ⟶ F) (m n : ℕ) (X : C) :
  (dependentNatTransIterate C F η ((m+m)+n)).app X ≫ (dependentEndofunctorIterateTripleBlockIso C F m n X).hom = ((dependentNatTransIterate C F η n).app X ≫ (dependentEndofunctorIterate C F n).map ((dependentNatTransIterate C F η m).app X) ≫ (dependentEndofunctorIterate C F n).map ((dependentEndofunctorIterate C F m).map ((dependentNatTransIterate C F η m).app X))) := by
  rw [dependentEndofunctorIterateTripleBlockIso_hom, ← Category.assoc, dependentNatTransIterate_add_app_alt]
  rw [Category.assoc, ← Functor.map_comp, dependentNatTransIterate_add_app_alt, Functor.map_comp]

theorem dependentNatTransIterate_tripleBlock_app_inv (η : 𝟭 C ⟶ F) (m n : ℕ) (X : C) :
  (dependentNatTransIterate C F η ((m+m)+n)).app X = ((dependentNatTransIterate C F η n).app X ≫ (dependentEndofunctorIterate C F n).map ((dependentNatTransIterate C F η m).app X) ≫ (dependentEndofunctorIterate C F n).map ((dependentEndofunctorIterate C F m).map ((dependentNatTransIterate C F η m).app X))) ≫ (dependentEndofunctorIterateTripleBlockIso C F m n X).inv := by
  calc
    (dependentNatTransIterate C F η ((m+m)+n)).app X = ((dependentNatTransIterate C F η ((m+m)+n)).app X ≫ (dependentEndofunctorIterateTripleBlockIso C F m n X).hom) ≫ (dependentEndofunctorIterateTripleBlockIso C F m n X).inv := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = ((dependentNatTransIterate C F η n).app X ≫ (dependentEndofunctorIterate C F n).map ((dependentNatTransIterate C F η m).app X) ≫ (dependentEndofunctorIterate C F n).map ((dependentEndofunctorIterate C F m).map ((dependentNatTransIterate C F η m).app X))) ≫ (dependentEndofunctorIterateTripleBlockIso C F m n X).inv := congrArg (fun u => u ≫ (dependentEndofunctorIterateTripleBlockIso C F m n X).inv) (dependentNatTransIterate_tripleBlock_app C F η m n X)
end VasiuICM
set_option pp.universes true
#check @VasiuICM.dependentEndofunctorIterateTripleBlockIso
#print axioms VasiuICM.dependentEndofunctorIterateTripleBlockIso
#check @VasiuICM.dependentEndofunctorIterateTripleBlockIso_hom
#print axioms VasiuICM.dependentEndofunctorIterateTripleBlockIso_hom
#check @VasiuICM.dependentNatTransIterate_tripleBlock_app
#print axioms VasiuICM.dependentNatTransIterate_tripleBlock_app
#check @VasiuICM.dependentNatTransIterate_tripleBlock_app_inv
#print axioms VasiuICM.dependentNatTransIterate_tripleBlock_app_inv
