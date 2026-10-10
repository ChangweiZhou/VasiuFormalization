import RequestProject.Vasiu.WeierstrassCubicScalingAffineRingBase

/-! # The affine X coordinate under projective scaling -/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) (u : Aˣ)

@[simp] theorem affineScalingRingHom_X :
    affineScalingRingHom W u (affineX W) =
      algebraMap A (AffineCoordinateRing (scalingCurve W u)) ((u : A) ^ 2) *
        affineX (scalingCurve W u) := by
  simp only [affineScalingRingHom_apply, affineToChart_x, ratio,
    zChartScalingMap_mk, chartToAffine_mk]
  change dehomCubic (scalingCurve W u)
    (scalingCoordinateEquiv W u (quotientMap W (X (0 : Fin 3)))) = _
  rw [scalingCoordinateEquiv_x, map_mul, scaling_dehomCubic_constant]
  simp [dehomCubic_quotientMap, dehomogenize, affineX]


end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.affineScalingRingHom_X
