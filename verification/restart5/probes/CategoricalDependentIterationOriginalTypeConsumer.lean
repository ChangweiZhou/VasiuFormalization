import RequestProject.Reuse.CategoricalDependentIteration
set_option pp.universes true
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uC vC
variable (C : Type uC) [Category.{vC} C] (F : C ⥤ C)
def consume_dependentEndofunctorIterate : ℕ → (C ⥤ C) := dependentEndofunctorIterate C F

def consume_dependentNatTransIterate (η : 𝟭 C ⟶ F) : (n : ℕ) → (𝟭 C ⟶ (dependentEndofunctorIterate C F n)) := dependentNatTransIterate C F η

def consume_dependentEndofunctorIterate_zero : (dependentEndofunctorIterate C F 0) = 𝟭 C := dependentEndofunctorIterate_zero C F

def consume_dependentEndofunctorIterate_succ (n : ℕ) : (dependentEndofunctorIterate C F (n+1)) = (dependentEndofunctorIterate C F n) ⋙ F := dependentEndofunctorIterate_succ C F n

def consume_dependentNatTransIterate_zero_app (η : 𝟭 C ⟶ F) (X : C) :
  (dependentNatTransIterate C F η 0).app X = 𝟙 X := dependentNatTransIterate_zero_app C F η X

def consume_dependentNatTransIterate_succ_app (η : 𝟭 C ⟶ F) (n : ℕ) (X : C) :
  (dependentNatTransIterate C F η (n+1)).app X = (dependentNatTransIterate C F η n).app X ≫ η.app ((dependentEndofunctorIterate C F n).obj X) := dependentNatTransIterate_succ_app C F η n X

def consume_dependentNatTransIterate_succ_app_alt (η : 𝟭 C ⟶ F) (n : ℕ) (X : C) :
  (dependentNatTransIterate C F η (n+1)).app X = η.app X ≫ F.map ((dependentNatTransIterate C F η n).app X) := dependentNatTransIterate_succ_app_alt C F η n X

def reconstruct_iteratedFunctor (n : ℕ) : C ⥤ C where
  obj := (dependentEndofunctorIterate C F n).obj
  map := fun f => (dependentEndofunctorIterate C F n).map f
  map_id := (dependentEndofunctorIterate C F n).map_id
  map_comp := fun f g => (dependentEndofunctorIterate C F n).map_comp f g

def reconstruct_iteratedNatTrans (η : 𝟭 C ⟶ F) (n : ℕ) : 𝟭 C ⟶ (dependentEndofunctorIterate C F n) where
  app := (dependentNatTransIterate C F η n).app
  naturality := fun {_X _Y} f => (dependentNatTransIterate C F η n).naturality f

theorem consume_iterated_naturality (η : 𝟭 C ⟶ F) (n : ℕ) (X Y : C) (f : X ⟶ Y) :
  f ≫ (dependentNatTransIterate C F η n).app Y = (dependentNatTransIterate C F η n).app X ≫ (dependentEndofunctorIterate C F n).map f :=
  (dependentNatTransIterate C F η n).naturality f

theorem consume_iterated_map_id (n : ℕ) (X : C) :
  (dependentEndofunctorIterate C F n).map (𝟙 X) = 𝟙 ((dependentEndofunctorIterate C F n).obj X) := (dependentEndofunctorIterate C F n).map_id X

theorem consume_iterated_map_comp (n : ℕ) (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z) :
  (dependentEndofunctorIterate C F n).map (f ≫ g) = (dependentEndofunctorIterate C F n).map f ≫ (dependentEndofunctorIterate C F n).map g := (dependentEndofunctorIterate C F n).map_comp f g
end VasiuICM
