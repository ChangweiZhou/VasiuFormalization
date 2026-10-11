import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodFunctorTransportComposite

/-! Evaluation transport with its canonical isomorphism endpoints retained. -/

set_option autoImplicit false
universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄
open CategoryTheory

namespace VasiuICM.CategoricalRefinement

theorem evaluated_transport_composite_iso
    {D : Type u₁} [Category.{v₁} D]
    {E : Type u₂} [Category.{v₂} E]
    {K : Type u₃} [Category.{v₃} K]
    {L : Type u₄} [Category.{v₄} L]
    (T : D ⥤ E) (F : E ⥤ L) (H : D ⥤ K) (J : K ⥤ L)
    (e : T ⋙ F ≅ H ⋙ J)
    {X Y : D} {X₀ X' Y₀ Y' : E}
    (P₀ : T.obj X ≅ X₀) (P₁ : X₀ ≅ X')
    (Q₀ : T.obj Y ≅ Y₀) (Q₁ : Y₀ ≅ Y')
    (f : X ⟶ Y) (f' : X' ⟶ Y')
    (h : P₀.hom ≫ P₁.hom ≫ f' = T.map f ≫ Q₀.hom ≫ Q₁.hom) :
    F.map f' ≫ (F.mapIso (Q₀ ≪≫ Q₁).symm ≪≫ e.app Y).hom =
      (F.mapIso (P₀ ≪≫ P₁).symm ≪≫ e.app X).hom ≫ J.map (H.map f) := by
  exact evaluated_transport_composite T F H J e.hom P₀ P₁ Q₀ Q₁ f f' h

end VasiuICM.CategoricalRefinement

#print axioms VasiuICM.CategoricalRefinement.evaluated_transport_composite_iso
