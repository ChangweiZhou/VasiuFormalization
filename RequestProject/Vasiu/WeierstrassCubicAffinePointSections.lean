import RequestProject.Vasiu.WeierstrassCubicAffineSectionTangent
import RequestProject.Vasiu.WeierstrassCubicCommGroupScheme
import RequestProject.Vasiu.WeierstrassCubicOriginGeometry
import RequestProject.Crystalline.AnthropicRelativeGroupLawBridge

/-! # Affine Weierstrass points as sections of the original projective scheme

This uses the existing quotient evaluation and actual affine chart inclusion.
The distinguished point at infinity maps to the original identity section.
It is the carrier comparison needed to reuse the accepted field torsion results.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra

namespace VasiuICM.WeierstrassCubic

variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

def affineEquationAlgHom {x y : A} (h : W.toAffine.Equation x y) :
    AffineCoordinateRing W →ₐ[A] A where
  __ := negationAffineLift W (RingHom.id A) x y (by simpa using! h)
  commutes' a := negationAffineLift_base W (RingHom.id A) x y _ a

@[simp] theorem affineEquationAlgHom_X {x y : A} (h : W.toAffine.Equation x y) :
    affineEquationAlgHom W h (affineX W) = x :=
  negationAffineLift_X W (RingHom.id A) x y (by simpa using! h)

@[simp] theorem affineEquationAlgHom_Y {x y : A} (h : W.toAffine.Equation x y) :
    affineEquationAlgHom W h (affineY W) = y :=
  negationAffineLift_Y W (RingHom.id A) x y (by simpa using! h)

theorem affineCoordinateAlgHom_ext (f g : AffineCoordinateRing W →ₐ[A] A)
    (hx : f (affineX W) = g (affineX W))
    (hy : f (affineY W) = g (affineY W)) : f = g := by
  apply AlgHom.coe_ringHom_injective
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change f (algebraMap A (AffineCoordinateRing W) a) =
        g (algebraMap A (AffineCoordinateRing W) a)
      rw [f.commutes, g.commutes]
    · exact hx
  · exact hy

theorem affineCoordinateAlgHom_equation (f : AffineCoordinateRing W →ₐ[A] A) :
    W.toAffine.Equation (f (affineX W)) (f (affineY W)) := by
  have h := affineCoordinateRing_equation_map W f.toRingHom
  have hf : f.toRingHom.comp (algebraMap A (AffineCoordinateRing W)) = RingHom.id A := by
    ext a
    exact f.commutes a
  simpa only [hf, WeierstrassCurve.map_id] using! h

theorem affineEquationAlgHom_coordinates (f : AffineCoordinateRing W →ₐ[A] A) :
    affineEquationAlgHom W (affineCoordinateAlgHom_equation W f) = f := by
  apply affineCoordinateAlgHom_ext W <;> simp only [affineEquationAlgHom_X, affineEquationAlgHom_Y]

/-- The literal section attached to an affine point or the distinguished infinity point. -/
def affinePointToSection : W.toAffine.Point → SchemeHomOver
    (𝟙 (Spec (CommRingCat.of A))) (structureMorphism W)
  | .zero => ⟨yOriginSection W, yOriginSection_over W⟩
  | .some _ _ h => ⟨affineAlgSection W (affineEquationAlgHom W h.1), affineAlgSection_over W _⟩

@[simp] theorem affinePointToSection_zero :
    (affinePointToSection W 0).1 = yOriginSection W := rfl

@[simp] theorem affinePointToSection_some {x y : A} (h : W.toAffine.Nonsingular x y) :
    (affinePointToSection W (.some _ _ h)).1 = affineAlgSection W (affineEquationAlgHom W h.1) := rfl

/-- This comparison preserves distinct points on the original scheme carrier. -/
theorem affinePointToSection_injective [Nontrivial A] :
    Function.Injective (affinePointToSection W) := by
  intro P Q h
  have he := congrArg Subtype.val h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some _ _ hQ =>
      haveI := isEmpty_of_origin_eq_affine W (𝟙 _)
        (Spec.map (CommRingCat.ofHom (affineEquationAlgHom W hQ.1).toRingHom))
        (by simpa only [Category.id_comp] using! he)
      exact isEmptyElim (Classical.choice (inferInstance : Nonempty (Spec (CommRingCat.of A))))
  | @some x y hP =>
    cases Q with
    | zero =>
      haveI := isEmpty_of_origin_eq_affine W (𝟙 _)
        (Spec.map (CommRingCat.ofHom (affineEquationAlgHom W hP.1).toRingHom))
        (by simpa only [Category.id_comp] using! he.symm)
      exact isEmptyElim (Classical.choice (inferInstance : Nonempty (Spec (CommRingCat.of A))))
    | @some x' y' hQ =>
      change Spec.map (CommRingCat.ofHom (affineEquationAlgHom W hP.1).toRingHom) ≫
        affineChartInclusion W = Spec.map (CommRingCat.ofHom
          (affineEquationAlgHom W hQ.1).toRingHom) ≫ affineChartInclusion W at he
      have he' := Spec.map_injective ((cancel_mono (affineChartInclusion W)).mp he)
      have hx := congrArg (fun f : CommRingCat.of (AffineCoordinateRing W) ⟶
        CommRingCat.of A => f.hom (affineX W)) he'
      have hy := congrArg (fun f : CommRingCat.of (AffineCoordinateRing W) ⟶
        CommRingCat.of A => f.hom (affineY W)) he'
      change affineEquationAlgHom W hP.1 (affineX W) =
        affineEquationAlgHom W hQ.1 (affineX W) at hx
      change affineEquationAlgHom W hP.1 (affineY W) =
        affineEquationAlgHom W hQ.1 (affineY W) at hy
      rw [affineEquationAlgHom_X, affineEquationAlgHom_X] at hx
      rw [affineEquationAlgHom_Y, affineEquationAlgHom_Y] at hy
      subst x'
      subst y'
      rfl

end VasiuICM.WeierstrassCubic
