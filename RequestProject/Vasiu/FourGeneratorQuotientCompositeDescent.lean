import RequestProject.Vasiu.TwoGeneratorQuotientCompositeDescent

/-! Categorical two-by-two descent used for actual scalar multiplication
followed by the two-stage original cyclic quotient. -/
noncomputable section
universe u v
open CategoryTheory
namespace VasiuICM
variable {C : Type u} [Category.{v} C] {X Y Z : C}

theorem fourGeneratorQuotient_composite_descent
    (q₁ : X ⟶ Y) (q₂ : Y ⟶ Z) [Epi q₁]
    (a b s t : X ⟶ X) (s' t' : Y ⟶ Y)
    (h₁ : ∀ {T : C} (f : X ⟶ T), a ≫ f = f → b ≫ f = f →
      ∃! g : Y ⟶ T, q₁ ≫ g = f)
    (h₂ : ∀ {T : C} (f : Y ⟶ T), s' ≫ f = f → t' ≫ f = f →
      ∃! g : Z ⟶ T, q₂ ≫ g = f)
    (hs : s ≫ q₁ = q₁ ≫ s') (ht : t ≫ q₁ = q₁ ≫ t')
    {T : C} (f : X ⟶ T) (ha : a ≫ f = f) (hb : b ≫ f = f)
    (hsf : s ≫ f = f) (htf : t ≫ f = f) :
    ∃! g : Z ⟶ T, (q₁ ≫ q₂) ≫ g = f := by
  obtain ⟨f₁,hf₁,huniq₁⟩ := h₁ f ha hb
  have hinv (u : X ⟶ X) (u' : Y ⟶ Y)
      (hu : u ≫ q₁ = q₁ ≫ u') (huf : u ≫ f = f) : u' ≫ f₁ = f₁ := by
    apply (cancel_epi q₁).mp
    calc
      q₁ ≫ (u' ≫ f₁) = u ≫ (q₁ ≫ f₁) := by rw [← Category.assoc,← hu,Category.assoc]
      _ = f := by rw [hf₁,huf]
      _ = q₁ ≫ f₁ := hf₁.symm
  obtain ⟨g,hg,huniq₂⟩ := h₂ f₁ (hinv s s' hs hsf) (hinv t t' ht htf)
  refine ⟨g,?_,?_⟩
  · change (q₁ ≫ q₂) ≫ g = f
    rw [Category.assoc,hg,hf₁]
  · intro g' hg'
    apply huniq₂
    apply (cancel_epi q₁).mp
    rw [← Category.assoc,hg',hf₁]

end VasiuICM
#print axioms VasiuICM.fourGeneratorQuotient_composite_descent
