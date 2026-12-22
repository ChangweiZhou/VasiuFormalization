import RequestProject.Reuse.LiteralSchemeOverlapReadback
import RequestProject.Reuse.SchemeOverlapPullbackIso
import RequestProject.Reuse.IsoConjugationReadback
import RequestProject.Reuse.OpaqueReadbackTransport

/-! Normalize a genuine pair comparison on one further overlap. All carriers
are literal pullbacks. The original source is unchanged. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.LiteralNormalizedOverlap

variable {C₁ C₂ T T' X₁ X₂ : Scheme}
  (p₁ : X₁ ⟶ C₁) (p₂ : X₂ ⟶ C₂)
  (b₁ : T ⟶ C₁) (b₂ : T ⟶ C₂) (v : T' ⟶ T)
  (w₁ : T' ⟶ C₁) (w₂ : T' ⟶ C₂)
  (h₁ : v ≫ b₁ = w₁) (h₂ : v ≫ b₂ = w₂)
  (e : pullback p₁ b₁ ≅ pullback p₂ b₂)
  (he : e.hom ≫ pullback.snd p₂ b₂ = pullback.snd p₁ b₁)

def iso : pullback p₁ w₁ ≅ pullback p₂ w₂ :=
  (localizedRefinedModelFullIso p₁ b₁ v w₁ h₁).symm ≪≫
    SchemeOverlap.pullbackIso (pullback.snd p₁ b₁) (pullback.snd p₂ b₂) e he v ≪≫
    localizedRefinedModelFullIso p₂ b₂ v w₂ h₂

theorem readback {S : Scheme}
    (q₁ : S ⟶ pullback p₁ b₁) (q₂ : S ⟶ pullback p₂ b₂)
    (a : S ⟶ T')
    (g₁ : q₁ ≫ pullback.snd p₁ b₁ = a ≫ v)
    (g₂ : q₂ ≫ pullback.snd p₂ b₂ = a ≫ v)
    (hq : q₁ ≫ e.hom = q₂)
    (Q₁ : S ⟶ pullback p₁ w₁) (Q₂ : S ⟶ pullback p₂ w₂)
    (x₁ : q₁ ≫ pullback.fst p₁ b₁ = Q₁ ≫ pullback.fst p₁ w₁)
    (x₂ : q₂ ≫ pullback.fst p₂ b₂ = Q₂ ≫ pullback.fst p₂ w₂)
    (k₁ : a = Q₁ ≫ pullback.snd p₁ w₁)
    (k₂ : a = Q₂ ≫ pullback.snd p₂ w₂) :
    Q₁ ≫ (iso p₁ p₂ b₁ b₂ v w₁ w₂ h₁ h₂ e he).hom = Q₂ := by
  have H₁ : pullback.lift q₁ a g₁ ≫
      (localizedRefinedModelFullIso p₁ b₁ v w₁ h₁).hom = Q₁ := by
    apply literalAssociator_readback p₁ b₁ v w₁ h₁
    · simpa only [pullback.lift_fst_assoc] using! x₁
    · simpa only [pullback.lift_snd] using! k₁
  have H₂ : pullback.lift q₂ a g₂ ≫
      (localizedRefinedModelFullIso p₂ b₂ v w₂ h₂).hom = Q₂ := by
    apply literalAssociator_readback p₂ b₂ v w₂ h₂
    · simpa only [pullback.lift_fst_assoc] using! x₂
    · simpa only [pullback.lift_snd] using! k₂
  exact OpaqueReadbackTransport.of_maps_eq _ Q₁ _ Q₂ _ H₁ H₂
    (CategoryTheory.conjugatedIso_hom_readback
      (localizedRefinedModelFullIso p₁ b₁ v w₁ h₁)
      (SchemeOverlap.pullbackIso (pullback.snd p₁ b₁) (pullback.snd p₂ b₂) e he v)
      (localizedRefinedModelFullIso p₂ b₂ v w₂ h₂)
      (pullback.lift q₁ a g₁) (pullback.lift q₂ a g₂)
      (SchemeOverlap.lift_hom_readback _ _ e he v q₁ q₂ a g₁ g₂ hq))

end VasiuICM.LiteralNormalizedOverlap

namespace CategoryTheory
/-- Three genuine comparisons on one actual triple overlap satisfy the cocycle
when their maps from the same source agree and the first source map is epi. -/
theorem three_iso_cocycle_of_readbacks {C : Type*} [Category C]
    {S X₁ X₂ X₃ : C} (q₁ : S ⟶ X₁) (q₂ : S ⟶ X₂) (q₃ : S ⟶ X₃)
    [Epi q₁] (e₁₂ : X₁ ≅ X₂) (e₂₃ : X₂ ≅ X₃) (e₁₃ : X₁ ≅ X₃)
    (h₁₂ : q₁ ≫ e₁₂.hom = q₂) (h₂₃ : q₂ ≫ e₂₃.hom = q₃)
    (h₁₃ : q₁ ≫ e₁₃.hom = q₃) : e₁₂ ≪≫ e₂₃ = e₁₃ := by
  apply Iso.ext
  apply (cancel_epi q₁).mp
  change q₁ ≫ e₁₂.hom ≫ e₂₃.hom = q₁ ≫ e₁₃.hom
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ e₂₃.hom) h₁₂).trans (h₂₃.trans h₁₃.symm))
end CategoryTheory
#print axioms VasiuICM.LiteralNormalizedOverlap.readback
#print axioms CategoryTheory.three_iso_cocycle_of_readbacks
