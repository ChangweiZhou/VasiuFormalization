import RequestProject.Vasiu.ProjectiveChartOverlapBasicOpen
import RequestProject.Vasiu.ActualChartFunctionFieldBasis

/-! The literal chart-overlap denominator stays nonzero in the SAME target
function field. This supplies the field-target localization uniqueness gate. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

theorem chart_coordinate_generic_ne_zero (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) :
    letI := p1_isIntegral K
    let U := Proj.basicOpen (P1Grading K) (Xc i)
    letI : Nonempty U := chart_nonempty K i j hij
    (P1Proj K).germToFunctionField U
      (chartPolynomialRingEquiv K i j hij Polynomial.X) ≠ 0 := by
  letI := p1_isIntegral K
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  letI : Nonempty U := chart_nonempty K i j hij
  dsimp only
  intro h
  have hs : chartPolynomialRingEquiv K i j hij Polynomial.X = 0 :=
    (P1Proj K).germToFunctionField_injective U
      (h.trans ((P1Proj K).germToFunctionField U).hom.map_zero.symm)
  have hx : (Polynomial.X : Polynomial K) = 0 :=
    (chartPolynomialRingEquiv K i j hij).injective
      (hs.trans (map_zero (chartPolynomialRingEquiv K i j hij)).symm)
  exact Polynomial.X_ne_zero hx

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.chart_coordinate_generic_ne_zero
