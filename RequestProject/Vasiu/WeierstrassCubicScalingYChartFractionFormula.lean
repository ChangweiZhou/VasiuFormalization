import RequestProject.Vasiu.WeierstrassCubicScalingYChartGeometry
import RequestProject.Vasiu.WeierstrassCubicScalingYChartMapDirectCore

/-! # The exponent-one homogeneous fraction needed for origin preservation -/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open HomogeneousLocalization WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) (u : Aˣ)

theorem yChartScalingMap_mk_one (a : CoordinateRing W) (ha : a ∈ degree W 1) :
    yChartScalingMap W u (Away.mk (degree W) (y_mem_degree W) 1 a (by simpa using! ha)) =
      Away.mk (degree (scalingCurve W u)) (y_mem_degree (scalingCurve W u)) 1
        (scalingCoordinateEquiv W u a * scalingYInverseCoefficient W u)
        (by simpa using! (SetLike.mul_mem_graded
          (scalingCoordinateEquiv_mem_degree W u ha) (scalingYInverseCoefficient_mem W u))) :=
  ScalingYChartMapDirectCore.rescale_equiv_one W (scalingCurve W u)
    (scalingCoordinateEquiv W u)
    (fun _ _ ha => scalingCoordinateEquiv_mem_degree W u ha)
    (y W) (y_mem_degree W) (scalingYInverseCoefficient W u) (y (scalingCurve W u))
    (scalingYInverseCoefficient_mem W u) (scalingYDenominator_factor W u)
    (y_mem_degree (scalingCurve W u)) a ha

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.yChartScalingMap_mk_one
