import Mathlib.CategoryTheory.EpiMono

/-! Explicit categorical receiver. Its hypotheses are discharged by actual
cyclic quotients in the native middle-matrix application. -/
noncomputable section
universe u v
open CategoryTheory
namespace VasiuICM
variable {C : Type u} [Category.{v} C] {X Y Z : C}

theorem twoGeneratorQuotient_composite_descent
    (q₁ : X ⟶ Y) (q₂ : Y ⟶ Z) [Epi q₁]
    (a s : X ⟶ X) (t : Y ⟶ Y)
    (h₁ : ∀ {T : C} (f : X ⟶ T), a ≫ f = f → ∃! g : Y ⟶ T, q₁ ≫ g = f)
    (h₂ : ∀ {T : C} (f : Y ⟶ T), t ≫ f = f → ∃! g : Z ⟶ T, q₂ ≫ g = f)
    (hst : s ≫ q₁ = q₁ ≫ t)
    {T : C} (f : X ⟶ T) (ha : a ≫ f = f) (hs : s ≫ f = f) :
    ∃! g : Z ⟶ T, (q₁ ≫ q₂) ≫ g = f := by
  obtain ⟨f₁,hf₁,huniq₁⟩ := h₁ f ha
  have hInv : t ≫ f₁ = f₁ := by
    apply (cancel_epi q₁).mp
    calc
      q₁ ≫ (t ≫ f₁) = s ≫ (q₁ ≫ f₁) := by rw [← Category.assoc, ← hst, Category.assoc]
      _ = f := by rw [hf₁, hs]
      _ = q₁ ≫ f₁ := hf₁.symm
  obtain ⟨g,hg,huniq₂⟩ := h₂ f₁ hInv
  refine ⟨g, ?_, ?_⟩
  · change (q₁ ≫ q₂) ≫ g = f
    rw [Category.assoc, hg, hf₁]
  · intro g' hg'
    apply huniq₂
    apply (cancel_epi q₁).mp
    rw [← Category.assoc, hg', hf₁]

end VasiuICM
#print axioms VasiuICM.twoGeneratorQuotient_composite_descent
