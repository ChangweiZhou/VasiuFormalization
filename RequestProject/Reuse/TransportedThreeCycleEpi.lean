import Mathlib.CategoryTheory.EpiMono

set_option autoImplicit false
universe u v
namespace CategoryTheory
variable {C : Type u} [Category.{v} C]

/-- Transported readbacks reflect a three-cycle through the actual epi source. -/
theorem transported_threeCycle_of_epi
    {S₀ S₁ S₂ X₀ X₁ X₂ : C}
    (q₀ : S₀ ⟶ X₀) (q₁ : S₁ ⟶ X₁) (q₂ : S₂ ⟶ X₂) [Epi q₀]
    (e₀ : X₀ ⟶ X₁) (e₁ : X₁ ⟶ X₂) (e₂ : X₂ ⟶ X₀)
    (r₀ : S₀ ⟶ S₁) (r₁ : S₁ ⟶ S₂) (r₂ : S₂ ⟶ S₀)
    (h₀ : q₀ ≫ e₀ = r₀ ≫ q₁) (h₁ : q₁ ≫ e₁ = r₁ ≫ q₂)
    (h₂ : q₂ ≫ e₂ = r₂ ≫ q₀) (hr : r₀ ≫ r₁ ≫ r₂ = 𝟙 _) :
    e₀ ≫ e₁ ≫ e₂ = 𝟙 _ := by
  apply (cancel_epi q₀).mp
  calc
    q₀ ≫ (e₀ ≫ e₁ ≫ e₂) = (q₀ ≫ e₀) ≫ e₁ ≫ e₂ := by
      simp only [Category.assoc]
    _ = (r₀ ≫ q₁) ≫ e₁ ≫ e₂ := by rw [h₀]
    _ = r₀ ≫ (q₁ ≫ e₁) ≫ e₂ := by simp only [Category.assoc]
    _ = r₀ ≫ (r₁ ≫ q₂) ≫ e₂ := by rw [h₁]
    _ = r₀ ≫ r₁ ≫ (q₂ ≫ e₂) := by simp only [Category.assoc]
    _ = r₀ ≫ r₁ ≫ (r₂ ≫ q₀) := by rw [h₂]
    _ = (r₀ ≫ r₁ ≫ r₂) ≫ q₀ := by simp only [Category.assoc]
    _ = q₀ ≫ 𝟙 _ := by rw [hr,Category.id_comp,Category.comp_id]

end CategoryTheory
