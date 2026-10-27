import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! Exact image of the actual pullback map of two open charts over a mono
base chart. Native pullbackFstFstIso supplies the genuine comparison; no
pointwise uniqueness for arbitrary scheme fibre products is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem pullbackOpenChart_opensRange
    {X Y S X' Y' S' : Scheme.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) (f' : X' ⟶ S') (g' : Y' ⟶ S')
    (i₁ : X ⟶ X') (i₂ : Y ⟶ Y') (i₃ : S ⟶ S')
    (e₁ : f ≫ i₃ = i₁ ≫ f') (e₂ : g ≫ i₃ = i₂ ≫ g')
    [IsOpenImmersion i₁] [IsOpenImmersion i₂] [Mono i₃] :
    (pullback.map f g f' g' i₁ i₂ i₃ e₁ e₂).opensRange =
      (pullback.fst f' g') ⁻¹ᵁ i₁.opensRange ⊓
        (pullback.snd f' g') ⁻¹ᵁ i₂.opensRange := by
  apply TopologicalSpace.Opens.ext
  change Set.range (pullback.map f g f' g' i₁ i₂ i₃ e₁ e₂) = _
  rw [pullback_map_eq_pullbackFstFstIso_inv]
  change ((pullbackFstFstIso f g f' g' i₁ i₂ i₃ e₁ e₂).inv ≫
      pullback.snd
        (pullback.fst (pullback.fst f' g') i₁)
        (pullback.fst (pullback.snd f' g') i₂) ≫
      pullback.fst (pullback.snd f' g') i₂).opensRange.1 = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  change Set.range (pullback.snd
      (pullback.fst (pullback.fst f' g') i₁)
      (pullback.fst (pullback.snd f' g') i₂) ≫
        pullback.fst (pullback.snd f' g') i₂) = _
  rw [← pullback.condition, IsOpenImmersion.range_pullback_to_base_of_left,
    IsOpenImmersion.range_pullbackFst, IsOpenImmersion.range_pullbackFst]
  rfl
end VasiuICM
#print axioms VasiuICM.pullbackOpenChart_opensRange
