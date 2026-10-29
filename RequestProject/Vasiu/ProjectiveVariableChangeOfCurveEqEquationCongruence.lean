import RequestProject.Vasiu.ProjectiveVariableChangeOfCurveEq
import RequestProject.Vasiu.WeierstrassCubicAffinePointSections

/-! Two coefficient identifications of the SAME changed curve preserve the
same actual affine equation section after its native map to the original. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.WeierstrassCubic
variable {K : Type u} [CommRing K]

theorem projectiveVariableChangeIsoOfCurveEq_equation_congr
    (W : WeierstrassCurve K) (v : WeierstrassCurve.VariableChange K)
    (W₁ W₂ : WeierstrassCurve K) (h₁ : v • W = W₁) (h₂ : v • W = W₂)
    (x y : K) (e₁ : W₁.toAffine.Equation x y) (e₂ : W₂.toAffine.Equation x y) :
    affineAlgSection W₁ (affineEquationAlgHom W₁ e₁) ≫
        (projectiveVariableChangeIsoOfCurveEq W v W₁ h₁).hom =
      affineAlgSection W₂ (affineEquationAlgHom W₂ e₂) ≫
        (projectiveVariableChangeIsoOfCurveEq W v W₂ h₂).hom := by
  have he : W₁ = W₂ := h₁.symm.trans h₂
  cases he
  rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.projectiveVariableChangeIsoOfCurveEq_equation_congr
