import RequestProject.Vasiu.WeierstrassCubicScalingZChartFractionFormula
import RequestProject.Vasiu.WeierstrassCubicScalingZChartCoefficientFormula
import RequestProject.Vasiu.WeierstrassCubicScalingRingCompositionCore

/-! # The actual affine scaling map and its coefficient map -/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) (u : Aˣ)

/-- The actual affine-equation map induced by the projective scaling map. -/
def affineScalingRingHom : AffineCoordinateRing W →+* AffineCoordinateRing (scalingCurve W u) :=
  ((chartToAffine (scalingCurve W u)).comp (zChartScalingMap W u)).comp (affineToChart W)

theorem affineScalingRingHom_apply (a : AffineCoordinateRing W) :
    affineScalingRingHom W u a =
      chartToAffine (scalingCurve W u) (zChartScalingMap W u (affineToChart W a)) :=
  ScalingRingCompositionCore.comp_three_apply (affineToChart W) (zChartScalingMap W u)
    (chartToAffine (scalingCurve W u)) a

@[simp] theorem affineScalingRingHom_base (a : A) :
    affineScalingRingHom W u (algebraMap A (AffineCoordinateRing W) a) =
      algebraMap A (AffineCoordinateRing (scalingCurve W u)) a := by
  rw [affineScalingRingHom_apply, affineToChart_base, zChartScalingMap_base, chartToAffine_base]

theorem scaling_dehomCubic_constant (V : WeierstrassCurve A) (a : A) :
    dehomCubic V (quotientMap V (C a)) = algebraMap A (AffineCoordinateRing V) a := by
  rw [dehomCubic_quotientMap]
  simp only [dehomogenize, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  have h := (Ideal.Quotient.mkₐ A (affineIdeal V)).commutes a
  simpa only [Polynomial.algebraMap_apply, Algebra.algebraMap_self] using! h


end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.affineScalingRingHom_base
#print axioms VasiuICM.WeierstrassCubic.scaling_dehomCubic_constant
