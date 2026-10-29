import Mathlib.CategoryTheory.Category.Basic

universe v u
open CategoryTheory
namespace VasiuICM

theorem compatible_of_common_overlap
    {C : Type u} [Category.{v} C] {A B₁ B₂ Z D₁ D₂ X : C}
    (l : A ⟶ B₁) (r : A ⟶ B₂) (f₁ : B₁ ⟶ D₁) (f₂ : B₂ ⟶ D₂)
    (a : A ⟶ Z) (l' : Z ⟶ D₁) (r' : Z ⟶ D₂)
    (i₁ : D₁ ⟶ X) (i₂ : D₂ ⟶ X)
    (hl : a ≫ l' = l ≫ f₁) (hr : a ≫ r' = r ≫ f₂)
    (hi : l' ≫ i₁ = r' ≫ i₂) :
    l ≫ (f₁ ≫ i₁) = r ≫ (f₂ ≫ i₂) := by
  rw [← Category.assoc,← hl,Category.assoc,hi,← Category.assoc,hr,Category.assoc]

end VasiuICM
#print axioms VasiuICM.compatible_of_common_overlap
