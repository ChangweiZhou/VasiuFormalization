import RequestProject.Reuse.GenericSourceIntersection
import RequestProject.Reuse.GenericSourceComponent

/-! Original-source restriction readbacks for the literal intersection iso.
All scalar compatibilities remain explicit, independent equalities. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {A O F K₁ K₂ K₁₂ : Scheme}
  (a : A ⟶ O) (nu : F ⟶ O)
  (l : K₁₂ ⟶ K₁) (r : K₁₂ ⟶ K₂) (k₁ : K₁ ⟶ F) (k₂ : K₂ ⟶ F)
  (H : IsPullback l r k₁ k₂) (u : K₁₂ ⟶ O) (hu : (l ≫ k₁) ≫ nu = u)

theorem originalSourceIntersectionIso_first_restriction
    (u₁ : K₁ ⟶ O) (hk₁ : k₁ ≫ nu = u₁) (hu₁ : l ≫ u₁ = u) :
    (originalSourceIntersectionIso a nu l r k₁ k₂ H u hu).hom ≫
      pullback.fst _ _ ≫ (localizedRefinedModelFullIso a nu k₁ u₁ hk₁).hom =
      LiteralSchemeLift.restriction a u u₁ l hu₁ := by
  rw [← Category.assoc, originalSourceIntersectionIso_fst]
  have hA := localizedRefinedModelFullIso_inv_fst_fst a nu (l ≫ k₁) u hu
  have hK := congrArg (fun f => f ≫ l)
    (localizedRefinedModelFullIso_inv_snd a nu (l ≫ k₁) u hu)
  apply pullback.hom_ext
  · simpa only [Category.assoc, localizedRefinedModelFullIso_hom_fst,
      literalModelIntersectionLeft, LiteralSchemeLift.restriction_fst,
      LiteralSchemeLift.restriction_fst_assoc] using hA
  · simpa only [Category.assoc, localizedRefinedModelFullIso_hom_snd,
      literalModelIntersectionLeft, LiteralSchemeLift.restriction_snd] using hK

theorem originalSourceIntersectionIso_second_restriction
    (u₂ : K₂ ⟶ O) (hk₂ : k₂ ≫ nu = u₂) (hu₂ : r ≫ u₂ = u) :
    (originalSourceIntersectionIso a nu l r k₁ k₂ H u hu).hom ≫
      pullback.snd _ _ ≫ (localizedRefinedModelFullIso a nu k₂ u₂ hk₂).hom =
      LiteralSchemeLift.restriction a u u₂ r hu₂ := by
  rw [← Category.assoc, originalSourceIntersectionIso_snd]
  have hA := localizedRefinedModelFullIso_inv_fst_fst a nu (l ≫ k₁) u hu
  have hK := congrArg (fun f => f ≫ r)
    (localizedRefinedModelFullIso_inv_snd a nu (l ≫ k₁) u hu)
  apply pullback.hom_ext
  · simpa only [Category.assoc, localizedRefinedModelFullIso_hom_fst,
      literalModelIntersectionRight, LiteralSchemeLift.restriction_fst,
      LiteralSchemeLift.restriction_fst_assoc] using hA
  · simpa only [Category.assoc, localizedRefinedModelFullIso_hom_snd,
      literalModelIntersectionRight, LiteralSchemeLift.restriction_snd] using hK

end VasiuICM
