import RequestProject.Vasiu.NativeModelCoefficientRestrictionSections

/-! Literal cubic coefficient base change followed only by equality of the
coefficient-changed curve. Both the base and native origin are retained. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open WeierstrassCubic
variable {R K : Type u} [CommRing R] [CommRing K]
  (U : WeierstrassCurve R) (f : R →+* K) (W : WeierstrassCurve K)
  (h : U.map f = W)

def nativeCubicBaseChangeOfCurveEq :
    pullback (structureMorphism U) (Spec.map (CommRingCat.ofHom f)) ≅
      projectiveScheme W := by
  subst W
  exact nativeModelCoefficientRestrictionIso (structureMorphism U) U
    (Iso.refl _) (by simp) f

@[reassoc] theorem nativeCubicBaseChangeOfCurveEq_over :
    (nativeCubicBaseChangeOfCurveEq U f W h).hom ≫ structureMorphism W =
      pullback.snd (structureMorphism U) (Spec.map (CommRingCat.ofHom f)) := by
  subst W
  exact nativeModelCoefficientRestrictionIso_over (structureMorphism U) U
    (Iso.refl _) (by simp) f

theorem nativeCubicBaseChangeOfCurveEq_origin :
    sectionBaseChangeLift (structureMorphism U) (yOriginSection U)
      (yOriginSection_over U) (Spec.map (CommRingCat.ofHom f)) ≫
      (nativeCubicBaseChangeOfCurveEq U f W h).hom = yOriginSection W := by
  subst W
  exact nativeModelCoefficientRestrictionIso_origin (structureMorphism U) U
    (Iso.refl _) (by simp) f (yOriginSection U) (yOriginSection_over U) (by simp)

end VasiuICM
#print axioms VasiuICM.nativeCubicBaseChangeOfCurveEq
#print axioms VasiuICM.nativeCubicBaseChangeOfCurveEq_over
#print axioms VasiuICM.nativeCubicBaseChangeOfCurveEq_origin
