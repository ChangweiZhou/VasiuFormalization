import RequestProject.Vasiu.WeierstrassCubicScalingAffineRingBase

/-! # The affine Y coordinate under projective scaling -/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) (u : Aˣ)

@[simp] theorem affineScalingRingHom_Y :
    affineScalingRingHom W u (affineY W) =
      algebraMap A (AffineCoordinateRing (scalingCurve W u)) ((u : A) ^ 3) *
        affineY (scalingCurve W u) := by
  simp only [affineScalingRingHom_apply, affineToChart_y, ratio,
    zChartScalingMap_mk, chartToAffine_mk]
  change dehomCubic (scalingCurve W u)
    (scalingCoordinateEquiv W u (quotientMap W (X (1 : Fin 3)))) = _
  rw [scalingCoordinateEquiv_y, map_mul, scaling_dehomCubic_constant]
  simp [dehomCubic_quotientMap, dehomogenize, affineY]


end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.affineScalingRingHom_Y
