import RequestProject.Vasiu.NativeModelCoefficientRestrictionIso
import RequestProject.Vasiu.SectionGeometricFibreNonempty
import RequestProject.Vasiu.WeierstrassCubicCoefficientOrigins

/-! Actual section restriction, including the native origin, through the
constructed original-family coefficient-model comparison. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open WeierstrassCubic
variable {R B : Type u} [CommRing R] [CommRing B]
  {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of R))
  (W : WeierstrassCurve R) (e : X ≅ projectiveScheme W)
  (he : e.hom ≫ structureMorphism W = p) (f : R →+* B)

 theorem nativeModelCoefficientRestrictionIso_baseChanged_section
    (s : Spec (CommRingCat.of R) ⟶ X) (hs : s ≫ p = 𝟙 _)
    (t : Spec (CommRingCat.of R) ⟶ projectiveScheme W)
    (t' : Spec (CommRingCat.of B) ⟶ projectiveScheme (W.map f))
    (ht' : t' ≫ structureMorphism (W.map f) = 𝟙 _)
    (hmodel : s ≫ e.hom = t)
    (hcoeff : t' ≫ projectiveCoefficientMap W f = Spec.map (CommRingCat.ofHom f) ≫ t) :
    sectionBaseChangeLift p s hs (Spec.map (CommRingCat.ofHom f)) ≫
      (nativeModelCoefficientRestrictionIso p W e he f).hom = t' := by
  apply nativeModelCoefficientRestrictionIso_section p W e he f
  · exact sectionBaseChangeLift_snd p s hs _
  · exact ht'
  · rw [← Category.assoc,sectionBaseChangeLift_fst,Category.assoc,hmodel]
    exact hcoeff.symm

theorem nativeModelCoefficientRestrictionIso_origin
    (s : Spec (CommRingCat.of R) ⟶ X) (hs : s ≫ p = 𝟙 _)
    (hpoint : s ≫ e.hom = yOriginSection W) :
    sectionBaseChangeLift p s hs (Spec.map (CommRingCat.ofHom f)) ≫
      (nativeModelCoefficientRestrictionIso p W e he f).hom = yOriginSection (W.map f) :=
  nativeModelCoefficientRestrictionIso_baseChanged_section p W e he f s hs
    (yOriginSection W) (yOriginSection (W.map f)) (yOriginSection_over (W.map f))
    hpoint (yOriginSection_projectiveCoefficientMap W f)

end VasiuICM
#print axioms VasiuICM.nativeModelCoefficientRestrictionIso_origin
