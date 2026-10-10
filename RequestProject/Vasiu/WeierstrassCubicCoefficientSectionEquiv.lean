import RequestProject.Vasiu.WeierstrassCubicProjectiveBaseChange
import RequestProject.Reuse.AnthropicRelativeGroupLaw

/-! # Actual section equivalence for arbitrary coefficient base change

The original projective coefficient square is already proved cartesian.
Its universal property lifts every section over an arbitrary test scheme
uniquely to the literal coefficient-changed equation. The forward map is
postcomposition by the actual projective coefficient morphism.
-/

set_option autoImplicit false

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits NeronModelInfra

universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) (f : A →+* B)
variable {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of B))

/-- Postcompose an actual section by the original coefficient morphism. -/
def coefficientSectionOver
    (P : SchemeHomOver t (structureMorphism (W.map f))) :
    SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom f)) (structureMorphism W) :=
  ⟨P.1 ≫ projectiveCoefficientMap W f, by
    rw [Category.assoc, projectiveCoefficientMap_over, ← Category.assoc, P.2]⟩

@[simp] theorem coefficientSectionOver_val
    (P : SchemeHomOver t (structureMorphism (W.map f))) :
    (coefficientSectionOver W f t P).1 = P.1 ≫ projectiveCoefficientMap W f := rfl

/-- The cartesian square constructs a section on the literal mapped equation. -/
def coefficientSectionLift
    (P : SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom f)) (structureMorphism W)) :
    SchemeHomOver t (structureMorphism (W.map f)) :=
  ⟨pullback.lift P.1 t P.2 ≫ (projectiveCoefficient_isPullback W f).isoPullback.inv, by
    rw [Category.assoc, (projectiveCoefficient_isPullback W f).isoPullback_inv_snd,
      pullback.lift_snd]⟩

@[reassoc] theorem coefficientSectionLift_coefficientMap
    (P : SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom f)) (structureMorphism W)) :
    (coefficientSectionLift W f t P).1 ≫ projectiveCoefficientMap W f = P.1 := by
  change (pullback.lift P.1 t P.2 ≫
    (projectiveCoefficient_isPullback W f).isoPullback.inv) ≫
      projectiveCoefficientMap W f = P.1
  rw [Category.assoc, (projectiveCoefficient_isPullback W f).isoPullback_inv_fst,
    pullback.lift_fst]

@[simp] theorem coefficientSectionLift_sectionOver
    (P : SchemeHomOver t (structureMorphism (W.map f))) :
    coefficientSectionLift W f t (coefficientSectionOver W f t P) = P := by
  apply Subtype.ext
  apply (projectiveCoefficient_isPullback W f).hom_ext
  · exact coefficientSectionLift_coefficientMap W f t (coefficientSectionOver W f t P)
  · exact (coefficientSectionLift W f t (coefficientSectionOver W f t P)).2.trans P.2.symm

@[simp] theorem coefficientSectionOver_sectionLift
    (P : SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom f)) (structureMorphism W)) :
    coefficientSectionOver W f t (coefficientSectionLift W f t P) = P := by
  apply Subtype.ext
  exact coefficientSectionLift_coefficientMap W f t P

/-- Sections of the two original carriers correspond on every test scheme. -/
def coefficientSectionEquiv :
    SchemeHomOver t (structureMorphism (W.map f)) ≃
      SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom f)) (structureMorphism W) where
  toFun := coefficientSectionOver W f t
  invFun := coefficientSectionLift W f t
  left_inv := coefficientSectionLift_sectionOver W f t
  right_inv := coefficientSectionOver_sectionLift W f t

@[simp] theorem coefficientSectionEquiv_apply_val
    (P : SchemeHomOver t (structureMorphism (W.map f))) :
    (coefficientSectionEquiv W f t P).1 = P.1 ≫ projectiveCoefficientMap W f := rfl

@[reassoc] theorem coefficientSectionEquiv_symm_coefficientMap
    (P : SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom f)) (structureMorphism W)) :
    ((coefficientSectionEquiv W f t).symm P).1 ≫ projectiveCoefficientMap W f = P.1 :=
  coefficientSectionLift_coefficientMap W f t P

end VasiuICM.WeierstrassCubic
