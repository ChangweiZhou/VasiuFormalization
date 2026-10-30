import RequestProject.Vasiu.WeierstrassCubicCoefficientCompositionRestrictions

/-! Actual coefficient composition, via opaque restrictions to both original
charts and explicit transport of the iterated coefficient equation. -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
universe u
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
@[reassoc] theorem projectiveCoefficientMap_comp (W : WeierstrassCurve A)
    (f : A →+* B) (g : B →+* C) :
    projectiveCoefficientMap (W.map f) g ≫ projectiveCoefficientMap W f =
      eqToHom (congrArg projectiveScheme (W.map_map f g)) ≫
        projectiveCoefficientMap W (g.comp f) := by
  exact projective_hom_ext_y_z ((W.map f).map g) _ _
    (yAwayι_projectiveCoefficientMap_comp W f g)
    (zAwayι_projectiveCoefficientMap_comp W f g)
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.projectiveCoefficientMap_comp
