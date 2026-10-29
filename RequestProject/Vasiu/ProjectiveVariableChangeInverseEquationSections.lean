import RequestProject.Vasiu.ProjectiveVariableChangeEquationSections

/-! Inverse-direction readback for the actual native projective variable
change, using explicit transformed coordinates, not an assumed scheme map. -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
universe u
variable {A : Type u} [CommRing A]

theorem projectiveVariableChangeInverseEquationSection
    (W : WeierstrassCurve A) (v : WeierstrassCurve.VariableChange A)
    (W' : WeierstrassCurve A) (h : v • W = W')
    (x y x' y' : A) (hp : W.toAffine.Equation x y) (hp' : W'.toAffine.Equation x' y')
    (hx : (↑v.u⁻¹ : A)^2 * (x-v.r) = x')
    (hy : (↑v.u⁻¹ : A)^3 * (y-v.s*(x-v.r)-v.t) = y') :
    affineAlgSection W (affineEquationAlgHom W hp) ≫
      (projectiveVariableChangeIsoOfCurveEq W v W' h).inv =
      affineAlgSection W' (affineEquationAlgHom W' hp') := by
  have hx' : (v.u : A)^2*x'+v.r=x := by
    rw [←hx,←mul_assoc,←mul_pow,Units.mul_inv,one_pow,one_mul]
    ring
  have hy' : (v.u : A)^3*y'+(v.s*(v.u : A)^2)*x'+v.t=y := by
    have h2 : (v.u : A)^2*(↑v.u⁻¹ : A)^2=1 := by
      rw [←mul_pow,Units.mul_inv,one_pow]
    have h3 : (v.u : A)^3*(↑v.u⁻¹ : A)^3=1 := by
      rw [←mul_pow,Units.mul_inv,one_pow]
    rw [←hx,←hy]
    calc
      _ = ((v.u : A)^3*(↑v.u⁻¹ : A)^3)*(y-v.s*(x-v.r)-v.t) +
        v.s*((v.u : A)^2*(↑v.u⁻¹ : A)^2)*(x-v.r)+v.t := by ring
      _ = y := by rw [h2,h3]; ring
  have hs := projectiveVariableChangeIsoOfCurveEq_equationSection W v W' h
    x' y' x y hp' hp hx' hy'
  calc
    _ = (affineAlgSection W' (affineEquationAlgHom W' hp') ≫
        (projectiveVariableChangeIsoOfCurveEq W v W' h).hom) ≫
        (projectiveVariableChangeIsoOfCurveEq W v W' h).inv :=
      congrArg (fun s => s ≫ (projectiveVariableChangeIsoOfCurveEq W v W' h).inv) hs.symm
    _ = _ := by simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.projectiveVariableChangeInverseEquationSection
