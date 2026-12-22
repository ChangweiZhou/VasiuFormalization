import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodFunctorTransportIso

/-! Convert component notation while the natural isomorphisms are abstract. -/

set_option autoImplicit false
universe u₁ u₂ v₁ v₂
open CategoryTheory

namespace VasiuICM.CategoricalRefinement

theorem iso_app_compatibility
    {D : Type u₁} [Category.{v₁} D]
    {E : Type u₂} [Category.{v₂} E]
    {P P₀ P' Q Q₀ Q' : D ⥤ E}
    (eP₀ : P ≅ P₀) (eP₁ : P₀ ≅ P')
    (eQ₀ : Q ≅ Q₀) (eQ₁ : Q₀ ≅ Q')
    (M : D) (f : P.obj M ⟶ Q.obj M) (f' : P'.obj M ⟶ Q'.obj M)
    (h : eP₀.hom.app M ≫ eP₁.hom.app M ≫ f' =
      f ≫ eQ₀.hom.app M ≫ eQ₁.hom.app M) :
    (eP₀.app M).hom ≫ (eP₁.app M).hom ≫ f' =
      f ≫ (eQ₀.app M).hom ≫ (eQ₁.app M).hom := by
  simpa only [Iso.app_hom] using! h

end VasiuICM.CategoricalRefinement

#print axioms VasiuICM.CategoricalRefinement.iso_app_compatibility
