import RequestProject.Vasiu.EpiMutualFactorizationIso

/-! Categorical receiver for cyclic descent in stages. All generator
invariance and descent hypotheses are explicit here; an actual application
must supply them from its native cyclic quotient constructions. -/
noncomputable section
universe u v
open CategoryTheory
namespace VasiuICM
variable {C : Type u} [Category.{v} C] {X Y Z Q : C}

 theorem cyclicQuotient_descent_in_stages
    (q₁ : X ⟶ Y) (q₂ : Y ⟶ Z) (q : X ⟶ Q)
    [Epi q₁] [Epi q₂] [Epi q]
    (a s : X ⟶ X) (t : Y ⟶ Y)
    (h₁ : ∀ {T : C} (f : X ⟶ T), a ≫ f = f → ∃! g : Y ⟶ T, q₁ ≫ g = f)
    (h₂ : ∀ {T : C} (f : Y ⟶ T), t ≫ f = f → ∃! g : Z ⟶ T, q₂ ≫ g = f)
    (hq : ∀ {T : C} (f : X ⟶ T), s ≫ f = f → ∃! g : Q ⟶ T, q ≫ g = f)
    (ha : a ≫ q = q) (hs : s ≫ q = q)
    (ht : t ≫ q₂ = q₂) (hst : s ≫ q₁ = q₁ ≫ t) :
    ∃ e : Z ≅ Q, (q₁ ≫ q₂) ≫ e.hom = q ∧ q ≫ e.inv = q₁ ≫ q₂ := by
  have hF : s ≫ (q₁ ≫ q₂) = q₁ ≫ q₂ := by
    rw [← Category.assoc,hst,Category.assoc,ht]
  obtain ⟨f,hf,_⟩ := hq (q₁ ≫ q₂) hF
  obtain ⟨g,hg,_⟩ := h₁ q ha
  have hgInv : t ≫ g = g := by
    apply (cancel_epi q₁).mp
    calc
      q₁ ≫ (t ≫ g) = s ≫ (q₁ ≫ g) := by rw [← Category.assoc,← hst,Category.assoc]
      _ = q := by rw [hg,hs]
      _ = q₁ ≫ g := hg.symm
  obtain ⟨r,hr,_⟩ := h₂ g hgInv
  have hqr : (q₁ ≫ q₂) ≫ r = q := by
    rw [Category.assoc,hr,hg]
  exact ⟨epiMutualFactorizationIso q (q₁ ≫ q₂) f r hf hqr,hqr,hf⟩

end VasiuICM
#print axioms VasiuICM.cyclicQuotient_descent_in_stages
