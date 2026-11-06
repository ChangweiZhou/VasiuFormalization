import Mathlib.CategoryTheory.Iso

set_option autoImplicit false
universe v u
namespace VasiuICM
open CategoryTheory

/-- Abstract composition of four isomorphisms preserving one common ground.
The proof never inspects an isomorphism or any object construction. -/
theorem fourIso_ground_composition {C : Type u} [Category.{v} C]
    {X₀ X₁ X₂ X₃ X₄ S : C}
    (e₀ : X₀ ≅ X₁) (e₁ : X₁ ≅ X₂) (e₂ : X₂ ≅ X₃) (e₃ : X₃ ≅ X₄)
    (p₀ : X₀ ⟶ S) (p₁ : X₁ ⟶ S) (p₂ : X₂ ⟶ S)
    (p₃ : X₃ ⟶ S) (p₄ : X₄ ⟶ S)
    (h₀ : e₀.hom ≫ p₁ = p₀) (h₁ : e₁.hom ≫ p₂ = p₁)
    (h₂ : e₂.hom ≫ p₃ = p₂) (h₃ : e₃.hom ≫ p₄ = p₃) :
    (e₀ ≪≫ e₁ ≪≫ e₂ ≪≫ e₃).hom ≫ p₄ = p₀ := by
  simp only [Iso.trans_hom, Category.assoc]
  calc
    e₀.hom ≫ (e₁.hom ≫ (e₂.hom ≫ (e₃.hom ≫ p₄))) =
        e₀.hom ≫ (e₁.hom ≫ (e₂.hom ≫ p₃)) :=
      congrArg (fun t => e₀.hom ≫ (e₁.hom ≫ (e₂.hom ≫ t))) h₃
    _ = e₀.hom ≫ (e₁.hom ≫ p₂) :=
      congrArg (fun t => e₀.hom ≫ (e₁.hom ≫ t)) h₂
    _ = e₀.hom ≫ p₁ := congrArg (fun t => e₀.hom ≫ t) h₁
    _ = p₀ := h₀

end VasiuICM
#print axioms VasiuICM.fourIso_ground_composition
