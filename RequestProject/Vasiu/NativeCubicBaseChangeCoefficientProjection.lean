import RequestProject.Vasiu.NativeCubicBaseChangeOfCurveEq

/-! Literal original coefficient projection of the constructed Cartesian iso. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
open WeierstrassCubic
variable {R S : Type u} [CommRing R] [CommRing S]
  (W : WeierstrassCurve R) (f : R →+* S)

theorem nativeCubicBaseChange_hom_coefficientMap :
    (nativeCubicBaseChangeOfCurveEq W f (W.map f) rfl).hom ≫ projectiveCoefficientMap W f =
      pullback.fst (structureMorphism W) (Spec.map (CommRingCat.ofHom f)) := by
  simpa only [Category.comp_id] using!
    (nativeModelCoefficientRestrictionIso_hom_coefficientMap
      (structureMorphism W) W (Iso.refl _) (by simp) f)

theorem nativeCubicBaseChange_inv_projection :
    (nativeCubicBaseChangeOfCurveEq W f (W.map f) rfl).inv ≫
      pullback.fst (structureMorphism W) (Spec.map (CommRingCat.ofHom f)) =
        projectiveCoefficientMap W f := by
  rw [← nativeCubicBaseChange_hom_coefficientMap W f,Iso.inv_hom_id_assoc]

end VasiuICM
#print axioms VasiuICM.nativeCubicBaseChange_hom_coefficientMap
#print axioms VasiuICM.nativeCubicBaseChange_inv_projection
