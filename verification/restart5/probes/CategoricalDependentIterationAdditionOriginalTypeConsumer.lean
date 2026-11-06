import RequestProject.Reuse.CategoricalDependentIterationAddition
set_option pp.universes true
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uC vC
variable (C : Type uC) [Category.{vC} C] (F : C ⥤ C)
def consume_dependentEndofunctorIterateAddIso (m n : ℕ) : (dependentEndofunctorIterate C F (m+n)) ≅ (dependentEndofunctorIterate C F m) ⋙ (dependentEndofunctorIterate C F n) := dependentEndofunctorIterateAddIso C F m n
def consume_dependentEndofunctorIterateAddIso_zero_hom_app (m : ℕ) (X : C) :
  (dependentEndofunctorIterateAddIso C F m 0).hom.app X = 𝟙 ((dependentEndofunctorIterate C F m).obj X) := dependentEndofunctorIterateAddIso_zero_hom_app C F m X

def consume_dependentEndofunctorIterateAddIso_succ_hom_app (m n : ℕ) (X : C) :
  (dependentEndofunctorIterateAddIso C F m (n+1)).hom.app X = F.map ((dependentEndofunctorIterateAddIso C F m n).hom.app X) := dependentEndofunctorIterateAddIso_succ_hom_app C F m n X

def consume_dependentNatTransIterate_add_app (η : 𝟭 C ⟶ F) (m n : ℕ) (X : C) :
  (dependentNatTransIterate C F η (m+n)).app X ≫ (dependentEndofunctorIterateAddIso C F m n).hom.app X =
    (dependentNatTransIterate C F η m).app X ≫ (dependentNatTransIterate C F η n).app ((dependentEndofunctorIterate C F m).obj X) := dependentNatTransIterate_add_app C F η m n X

def consume_dependentNatTransIterate_add_app_alt (η : 𝟭 C ⟶ F) (m n : ℕ) (X : C) :
  (dependentNatTransIterate C F η (m+n)).app X ≫ (dependentEndofunctorIterateAddIso C F m n).hom.app X =
    (dependentNatTransIterate C F η n).app X ≫ (dependentEndofunctorIterate C F n).map ((dependentNatTransIterate C F η m).app X) := dependentNatTransIterate_add_app_alt C F η m n X

def reconstruct_addIso (m n : ℕ) : (dependentEndofunctorIterate C F (m+n)) ≅ (dependentEndofunctorIterate C F m) ⋙ (dependentEndofunctorIterate C F n) where
  hom := { app := (dependentEndofunctorIterateAddIso C F m n).hom.app, naturality := fun {_X _Y} g => (dependentEndofunctorIterateAddIso C F m n).hom.naturality g }
  inv := { app := (dependentEndofunctorIterateAddIso C F m n).inv.app, naturality := fun {_X _Y} g => (dependentEndofunctorIterateAddIso C F m n).inv.naturality g }
  hom_inv_id := (dependentEndofunctorIterateAddIso C F m n).hom_inv_id
  inv_hom_id := (dependentEndofunctorIterateAddIso C F m n).inv_hom_id

theorem consume_addIso_hom_inv (m n : ℕ) (X : C) :
  (dependentEndofunctorIterateAddIso C F m n).hom.app X ≫ (dependentEndofunctorIterateAddIso C F m n).inv.app X = 𝟙 _ := by
  exact congrArg (fun t => t.app X) (dependentEndofunctorIterateAddIso C F m n).hom_inv_id

theorem consume_addIso_inv_hom (m n : ℕ) (X : C) :
  (dependentEndofunctorIterateAddIso C F m n).inv.app X ≫ (dependentEndofunctorIterateAddIso C F m n).hom.app X = 𝟙 _ := by
  exact congrArg (fun t => t.app X) (dependentEndofunctorIterateAddIso C F m n).inv_hom_id
end VasiuICM
