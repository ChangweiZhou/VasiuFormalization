import RequestProject.Vasiu.WeierstrassCubicScalingProjective

/-! # Coefficients in the actual Z-chart scaling map -/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) (u : Aˣ)

@[simp] theorem zChartScalingMap_base (a : A) :
    zChartScalingMap W u (zChartBaseMap W a) = zChartBaseMap (scalingCurve W u) a :=
  scalingAwayMap_fromZeroRingHom W (scalingCurve W u)
    (scalingCoordinateEquiv W u).toRingEquiv.toRingHom
    (fun _ _ ha => scalingCoordinateEquiv_mem_degree W u ha)
    (scalingCoordinateEquiv_constant W u)
    (z W) (z (scalingCurve W u)) (scalingCoordinateEquiv_z W u) a


end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.zChartScalingMap_base
