import RequestProject.Vasiu.WeierstrassCubicScalingYChartGeometry
import RequestProject.Vasiu.WeierstrassCubicScalingYChartMapDirectCore

/-! # The coefficient formula for the actual Y-chart scaling map -/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) (u : Aˣ)

@[simp] theorem yChartScalingMap_base (a : A) :
    yChartScalingMap W u (yChartBaseMap W a) = yChartBaseMap (scalingCurve W u) a :=
  ScalingYChartMapDirectCore.rescale_equiv_fromZero W (scalingCurve W u)
    (scalingCoordinateEquiv W u)
    (fun _ _ ha => scalingCoordinateEquiv_mem_degree W u ha)
    (scalingCoordinateEquiv_constant W u)
    (y W) (scalingYInverseCoefficient W u) (y (scalingCurve W u))
    (scalingYInverseCoefficient_mem W u) (scalingYDenominator_factor W u) a

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.yChartScalingMap_base
