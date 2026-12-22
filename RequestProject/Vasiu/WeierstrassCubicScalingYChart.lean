import RequestProject.Vasiu.WeierstrassCubicScalingYChartFractionFormula
import RequestProject.Vasiu.WeierstrassCubicScalingYChartCoefficientFormula

/-! # Affine coordinate formulas for the actual Y-chart scaling map -/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) (u : Aˣ)

private theorem dehomYCubic_constant (V : WeierstrassCurve A) (a : A) :
    dehomYCubic V (quotientMap V (C a)) = (algebraMap A (YAffineRing V) : A →+* YAffineRing V) a := by
  rw [dehomYCubic_quotientMap]
  simp only [yDehomogenize, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  have h := (Ideal.Quotient.mkₐ A (yIdeal V)).commutes a
  simpa only [Polynomial.algebraMap_apply, Algebra.algebraMap_self] using! h

theorem yChartScalingMap_dehom_x :
    yChartToAffine (scalingCurve W u) (yChartScalingMap W u (yRatio W 0)) =
      (algebraMap A (YAffineRing (scalingCurve W u)) : A →+* YAffineRing (scalingCurve W u)) ((u : A) ^ 2) *
        affineU (scalingCurve W u) *
        (algebraMap A (YAffineRing (scalingCurve W u)) : A →+* YAffineRing (scalingCurve W u)) ((↑u⁻¹ : A) ^ 3) := by
  rw [yRatio, yChartScalingMap_mk_one W u (coord W 0) (coord_mem_degree W 0),
    yChartToAffine_mk, map_mul]
  change dehomYCubic (scalingCurve W u)
      (scalingCoordinateEquiv W u (quotientMap W (X (0 : Fin 3)))) * _ = _
  rw [scalingCoordinateEquiv_x, map_mul, dehomYCubic_constant]
  simp only [scalingYInverseCoefficient, dehomYCubic_constant]
  simp [dehomYCubic_quotientMap, yDehomogenize, affineU]

theorem yChartScalingMap_dehom_z :
    yChartToAffine (scalingCurve W u) (yChartScalingMap W u (yRatio W 2)) =
      affineV (scalingCurve W u) *
        (algebraMap A (YAffineRing (scalingCurve W u)) : A →+* YAffineRing (scalingCurve W u)) ((↑u⁻¹ : A) ^ 3) := by
  rw [yRatio, yChartScalingMap_mk_one W u (coord W 2) (coord_mem_degree W 2),
    yChartToAffine_mk, map_mul]
  change dehomYCubic (scalingCurve W u) (scalingCoordinateEquiv W u (z W)) * _ = _
  rw [scalingCoordinateEquiv_z]
  simp only [scalingYInverseCoefficient, dehomYCubic_constant]
  simp [z, dehomYCubic_quotientMap, yDehomogenize, affineV]

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.yAwayι_projectiveScaling
#print axioms VasiuICM.WeierstrassCubic.yChartScalingMap_dehom_x
#print axioms VasiuICM.WeierstrassCubic.yChartScalingMap_dehom_z
