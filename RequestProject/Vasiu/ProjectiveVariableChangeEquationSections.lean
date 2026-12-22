import RequestProject.Vasiu.ProjectiveVariableChangeOfCurveEq
import RequestProject.Vasiu.WeierstrassCubicAffinePointSections

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
universe u
variable {A : Type u} [CommRing A]

theorem projectiveVariableChangeIsoOfCurveEq_equationSection
    (W : WeierstrassCurve A) (v : WeierstrassCurve.VariableChange A)
    (W' : WeierstrassCurve A) (h : v • W = W')
    (x' y' x y : A) (hp' : W'.toAffine.Equation x' y') (hp : W.toAffine.Equation x y)
    (hx : (v.u : A)^2 * x' + v.r = x)
    (hy : (v.u : A)^3 * y' + (v.s * (v.u : A)^2) * x' + v.t = y) :
    affineAlgSection W' (affineEquationAlgHom W' hp') ≫
      (projectiveVariableChangeIsoOfCurveEq W v W' h).hom =
      affineAlgSection W (affineEquationAlgHom W hp) := by
  refine projectiveVariableChangeIsoOfCurveEq_section W v W' h
    (affineEquationAlgHom W' hp') (affineEquationAlgHom W hp) ?_ ?_
  · simpa only [affineEquationAlgHom_X] using! hx
  · simpa only [affineEquationAlgHom_X,affineEquationAlgHom_Y] using! hy

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.projectiveVariableChangeIsoOfCurveEq_equationSection
