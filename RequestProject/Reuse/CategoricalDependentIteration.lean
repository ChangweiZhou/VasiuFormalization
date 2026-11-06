import Mathlib.CategoryTheory.Functor.Category
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uC vC
variable (C : Type uC) [Category.{vC} C] (F : C ⥤ C)
def dependentEndofunctorIterate : ℕ → (C ⥤ C)
  | 0 => 𝟭 C
  | n + 1 => dependentEndofunctorIterate n ⋙ F

theorem dependentEndofunctorIterate_zero : (dependentEndofunctorIterate C F 0) = 𝟭 C := by
  rfl

theorem dependentEndofunctorIterate_succ (n : ℕ) : (dependentEndofunctorIterate C F (n+1)) = (dependentEndofunctorIterate C F n) ⋙ F := by
  rfl

def dependentNatTransIterate (η : 𝟭 C ⟶ F) : (n : ℕ) → (𝟭 C ⟶ (dependentEndofunctorIterate C F n))
  | 0 => 𝟙 (𝟭 C)
  | n + 1 => {
      app := fun X => (dependentNatTransIterate η n).app X ≫ η.app ((dependentEndofunctorIterate C F n).obj X)
      naturality := by
        intro X Y f
        change f ≫ ((dependentNatTransIterate η n).app Y ≫ η.app ((dependentEndofunctorIterate C F n).obj Y)) =
          ((dependentNatTransIterate η n).app X ≫ η.app ((dependentEndofunctorIterate C F n).obj X)) ≫ F.map ((dependentEndofunctorIterate C F n).map f)
        have h₁ : f ≫ (dependentNatTransIterate η n).app Y = (dependentNatTransIterate η n).app X ≫ (dependentEndofunctorIterate C F n).map f :=
          (dependentNatTransIterate η n).naturality f
        have h₂ : (dependentEndofunctorIterate C F n).map f ≫ η.app ((dependentEndofunctorIterate C F n).obj Y) =
            η.app ((dependentEndofunctorIterate C F n).obj X) ≫ F.map ((dependentEndofunctorIterate C F n).map f) :=
          η.naturality ((dependentEndofunctorIterate C F n).map f)
        rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc] }

theorem dependentNatTransIterate_zero_app (η : 𝟭 C ⟶ F) (X : C) :
  (dependentNatTransIterate C F η 0).app X = 𝟙 X := by
  rfl

theorem dependentNatTransIterate_succ_app (η : 𝟭 C ⟶ F) (n : ℕ) (X : C) :
  (dependentNatTransIterate C F η (n+1)).app X = (dependentNatTransIterate C F η n).app X ≫ η.app ((dependentEndofunctorIterate C F n).obj X) := by
  rfl

theorem dependentNatTransIterate_succ_app_alt (η : 𝟭 C ⟶ F) (n : ℕ) (X : C) :
  (dependentNatTransIterate C F η (n+1)).app X = η.app X ≫ F.map ((dependentNatTransIterate C F η n).app X) := by
  exact η.naturality ((dependentNatTransIterate C F η n).app X)
end VasiuICM
set_option pp.universes true
#check @VasiuICM.dependentEndofunctorIterate
#print axioms VasiuICM.dependentEndofunctorIterate
#check @VasiuICM.dependentEndofunctorIterate_zero
#print axioms VasiuICM.dependentEndofunctorIterate_zero
#check @VasiuICM.dependentEndofunctorIterate_succ
#print axioms VasiuICM.dependentEndofunctorIterate_succ
#check @VasiuICM.dependentNatTransIterate
#print axioms VasiuICM.dependentNatTransIterate
#check @VasiuICM.dependentNatTransIterate_zero_app
#print axioms VasiuICM.dependentNatTransIterate_zero_app
#check @VasiuICM.dependentNatTransIterate_succ_app
#print axioms VasiuICM.dependentNatTransIterate_succ_app
#check @VasiuICM.dependentNatTransIterate_succ_app_alt
#print axioms VasiuICM.dependentNatTransIterate_succ_app_alt
