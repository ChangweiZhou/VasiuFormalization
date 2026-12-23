import RequestProject.Vasiu.WeierstrassCubicVariableChangeAffineSections
import RequestProject.Vasiu.WeierstrassCubicVariableChangeGroupOrigin

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
universe u
variable {A : Type u} [CommRing A]
variable (W : WeierstrassCurve A) (v : WeierstrassCurve.VariableChange A)
  (W' : WeierstrassCurve A) (h : v • W = W')

/-- The original native variable-change isomorphism with its target equation
identified by an actual coefficient equality. Direction: changed to original. -/
def projectiveVariableChangeIsoOfCurveEq : projectiveScheme W' ≅ projectiveScheme W :=
  eqToIso (congrArg projectiveScheme h.symm) ≪≫ projectiveVariableChangeIso W v

@[reassoc] theorem projectiveVariableChangeIsoOfCurveEq_over :
    (projectiveVariableChangeIsoOfCurveEq W v W' h).hom ≫ structureMorphism W =
      structureMorphism W' := by
  subst W'
  simpa only [projectiveVariableChangeIsoOfCurveEq, eqToIso_refl, Iso.trans_hom,
    Iso.refl_hom, Category.id_comp] using! projectiveVariableChange_over W v

@[reassoc] theorem projectiveVariableChangeIsoOfCurveEq_origin [W.IsElliptic] :
    yOriginSection W' ≫ (projectiveVariableChangeIsoOfCurveEq W v W' h).hom =
      yOriginSection W := by
  subst W'
  simpa only [projectiveVariableChangeIsoOfCurveEq, eqToIso_refl, Iso.trans_hom,
    Iso.refl_hom, Category.id_comp] using! projectiveVariableChange_origin_of_addition W v

@[reassoc] theorem projectiveVariableChangeIsoOfCurveEq_section
    (f : AffineCoordinateRing W' →ₐ[A] A) (g : AffineCoordinateRing W →ₐ[A] A)
    (hx : (v.u : A)^2 * f (affineX W') + v.r = g (affineX W))
    (hy : (v.u : A)^3 * f (affineY W') +
      (v.s * (v.u : A)^2) * f (affineX W') + v.t = g (affineY W)) :
    affineAlgSection W' f ≫ (projectiveVariableChangeIsoOfCurveEq W v W' h).hom =
      affineAlgSection W g := by
  subst W'
  simpa only [projectiveVariableChangeIsoOfCurveEq, eqToIso_refl, Iso.trans_hom,
    Iso.refl_hom, Category.id_comp] using!
    affineAlgSection_projectiveVariableChange_of_coordinates W v f g hx hy

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.projectiveVariableChangeIsoOfCurveEq_section
