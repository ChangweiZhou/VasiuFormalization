import RequestProject.Vasiu.WeierstrassCubicProjectiveBaseChange

/-! # The actual coefficient comparison after an arbitrary test base change

Pasting the ordinary test pullback with the proved projective coefficient
square constructs an isomorphism of the original test carriers. The original
coefficient morphism itself is not assumed to be an isomorphism.
-/

set_option autoImplicit false

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits

universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) (f : A →+* B)
variable {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of B))

theorem projectiveCoefficientTest_isPullback :
    IsPullback
      (pullback.fst (structureMorphism (W.map f)) t ≫ projectiveCoefficientMap W f)
      (pullback.snd (structureMorphism (W.map f)) t)
      (structureMorphism W) (t ≫ Spec.map (CommRingCat.ofHom f)) :=
  (IsPullback.of_hasPullback (structureMorphism (W.map f)) t).paste_horiz
    (projectiveCoefficient_isPullback W f)

/-- The comparison of the two literal carriers over every test scheme. -/
def projectiveCoefficientTestIso :
    pullback (structureMorphism (W.map f)) t ≅
      pullback (structureMorphism W) (t ≫ Spec.map (CommRingCat.ofHom f)) :=
  (projectiveCoefficientTest_isPullback W f t).isoPullback

@[reassoc (attr := simp)] theorem projectiveCoefficientTestIso_hom_fst :
    (projectiveCoefficientTestIso W f t).hom ≫
      pullback.fst (structureMorphism W) (t ≫ Spec.map (CommRingCat.ofHom f)) =
    pullback.fst (structureMorphism (W.map f)) t ≫ projectiveCoefficientMap W f :=
  (projectiveCoefficientTest_isPullback W f t).isoPullback_hom_fst

@[reassoc (attr := simp)] theorem projectiveCoefficientTestIso_hom_snd :
    (projectiveCoefficientTestIso W f t).hom ≫
      pullback.snd (structureMorphism W) (t ≫ Spec.map (CommRingCat.ofHom f)) =
    pullback.snd (structureMorphism (W.map f)) t :=
  (projectiveCoefficientTest_isPullback W f t).isoPullback_hom_snd

end VasiuICM.WeierstrassCubic
