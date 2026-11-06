import RequestProject.Reuse.CategoricalDependentIterationTripleBlock
set_option pp.universes true
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uC vC
variable (C : Type uC) [Category.{vC} C] (F : C ⥤ C)
def consume_dependentEndofunctorIterateTripleBlockIso (m n : ℕ) (X : C) :
  (dependentEndofunctorIterate C F ((m+m)+n)).obj X ≅ (dependentEndofunctorIterate C F n).obj ((dependentEndofunctorIterate C F m).obj ((dependentEndofunctorIterate C F m).obj X)) := dependentEndofunctorIterateTripleBlockIso C F m n X
def consume_dependentEndofunctorIterateTripleBlockIso_hom (m n : ℕ) (X : C) :
  (dependentEndofunctorIterateTripleBlockIso C F m n X).hom = (dependentEndofunctorIterateAddIso C F (m+m) n).hom.app X ≫ (dependentEndofunctorIterate C F n).map ((dependentEndofunctorIterateAddIso C F m m).hom.app X) := dependentEndofunctorIterateTripleBlockIso_hom C F m n X

def consume_dependentNatTransIterate_tripleBlock_app (η : 𝟭 C ⟶ F) (m n : ℕ) (X : C) :
  (dependentNatTransIterate C F η ((m+m)+n)).app X ≫ (dependentEndofunctorIterateTripleBlockIso C F m n X).hom = ((dependentNatTransIterate C F η n).app X ≫ (dependentEndofunctorIterate C F n).map ((dependentNatTransIterate C F η m).app X) ≫ (dependentEndofunctorIterate C F n).map ((dependentEndofunctorIterate C F m).map ((dependentNatTransIterate C F η m).app X))) := dependentNatTransIterate_tripleBlock_app C F η m n X

def consume_dependentNatTransIterate_tripleBlock_app_inv (η : 𝟭 C ⟶ F) (m n : ℕ) (X : C) :
  (dependentNatTransIterate C F η ((m+m)+n)).app X = ((dependentNatTransIterate C F η n).app X ≫ (dependentEndofunctorIterate C F n).map ((dependentNatTransIterate C F η m).app X) ≫ (dependentEndofunctorIterate C F n).map ((dependentEndofunctorIterate C F m).map ((dependentNatTransIterate C F η m).app X))) ≫ (dependentEndofunctorIterateTripleBlockIso C F m n X).inv := dependentNatTransIterate_tripleBlock_app_inv C F η m n X

def reconstruct_tripleBlockIso (m n : ℕ) (X : C) :
  (dependentEndofunctorIterate C F ((m+m)+n)).obj X ≅ (dependentEndofunctorIterate C F n).obj ((dependentEndofunctorIterate C F m).obj ((dependentEndofunctorIterate C F m).obj X)) where
  hom := (dependentEndofunctorIterateTripleBlockIso C F m n X).hom
  inv := (dependentEndofunctorIterateTripleBlockIso C F m n X).inv
  hom_inv_id := (dependentEndofunctorIterateTripleBlockIso C F m n X).hom_inv_id
  inv_hom_id := (dependentEndofunctorIterateTripleBlockIso C F m n X).inv_hom_id

theorem consume_tripleBlock_hom_inv (m n : ℕ) (X : C) : (dependentEndofunctorIterateTripleBlockIso C F m n X).hom ≫ (dependentEndofunctorIterateTripleBlockIso C F m n X).inv = 𝟙 _ := (dependentEndofunctorIterateTripleBlockIso C F m n X).hom_inv_id

theorem consume_tripleBlock_inv_hom (m n : ℕ) (X : C) : (dependentEndofunctorIterateTripleBlockIso C F m n X).inv ≫ (dependentEndofunctorIterateTripleBlockIso C F m n X).hom = 𝟙 _ := (dependentEndofunctorIterateTripleBlockIso C F m n X).inv_hom_id
end VasiuICM
