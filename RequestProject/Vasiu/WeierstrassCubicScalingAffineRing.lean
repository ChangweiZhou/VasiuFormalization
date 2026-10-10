import RequestProject.Vasiu.WeierstrassCubicScalingAffineRingX
import RequestProject.Vasiu.WeierstrassCubicScalingAffineRingY

/-! # The affine algebra map induced by projective scaling -/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) (u : Aˣ)

/-- Scaling fixes the coefficient ring on the affine equation quotient. -/
def affineScalingAlgHom :
    AffineCoordinateRing W →ₐ[A] AffineCoordinateRing (scalingCurve W u) where
  __ := affineScalingRingHom W u
  commutes' := affineScalingRingHom_base W u

theorem affineScalingRingHom_chartToAffine :
    (affineScalingRingHom W u).comp (chartToAffine W) =
      (chartToAffine (scalingCurve W u)).comp (zChartScalingMap W u) :=
  ScalingRingCompositionCore.comp_three_cancel (chartToAffine W) (affineToChart W)
    (zChartScalingMap W u) (chartToAffine (scalingCurve W u)) (affineToChart_chartToAffine W)


end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.affineScalingRingHom_chartToAffine
