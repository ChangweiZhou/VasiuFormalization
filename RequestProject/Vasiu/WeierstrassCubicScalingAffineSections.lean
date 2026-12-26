import RequestProject.Vasiu.WeierstrassCubicScalingAffineRing
import RequestProject.Vasiu.WeierstrassCubicAffineSectionAddition

set_option backward.isDefEq.respectTransparency false

/-! # Transport of actual affine sections under projective scaling -/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) (u : Aˣ)

@[reassoc] theorem affineChartInclusion_projectiveScaling :
    affineChartInclusion (scalingCurve W u) ≫ projectiveScaling W u =
      Spec.map (CommRingCat.ofHom (affineScalingRingHom W u)) ≫ affineChartInclusion W := by
  change (Spec.map (CommRingCat.ofHom (chartToAffine (scalingCurve W u))) ≫
      Proj.awayι (degree (scalingCurve W u)) (z (scalingCurve W u))
        (z_mem_degree (scalingCurve W u)) (by decide)) ≫ projectiveScaling W u = _
  rw [Category.assoc, zAwayι_projectiveScaling, ← Category.assoc]
  change _ = Spec.map (CommRingCat.ofHom (affineScalingRingHom W u)) ≫
    (Spec.map (CommRingCat.ofHom (chartToAffine W)) ≫
      Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide))
  rw [← Category.assoc]
  congr 1
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (affineScalingRingHom_chartToAffine W u).symm

/-- Transport of literal affine sections of the constructed projective cubics. -/
@[reassoc] theorem affineAlgSection_projectiveScaling
    (f : AffineCoordinateRing (scalingCurve W u) →ₐ[A] A) :
    affineAlgSection (scalingCurve W u) f ≫ projectiveScaling W u =
      affineAlgSection W (f.comp (affineScalingAlgHom W u)) := by
  rw [affineAlgSection, Category.assoc, affineChartInclusion_projectiveScaling,
    ← Category.assoc, ← Spec.map_comp]
  rfl

/-- A coordinate criterion for identifying transported marked sections. -/
@[reassoc] theorem affineAlgSection_projectiveScaling_of_coordinates
    (f : AffineCoordinateRing (scalingCurve W u) →ₐ[A] A)
    (g : AffineCoordinateRing W →ₐ[A] A)
    (hx : (u : A) ^ 2 * f (affineX (scalingCurve W u)) = g (affineX W))
    (hy : (u : A) ^ 3 * f (affineY (scalingCurve W u)) = g (affineY W)) :
    affineAlgSection (scalingCurve W u) f ≫ projectiveScaling W u = affineAlgSection W g := by
  rw [affineAlgSection_projectiveScaling]
  have hg : f.comp (affineScalingAlgHom W u) = g := by
    apply AlgHom.toRingHom_injective
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        change (f.comp (affineScalingAlgHom W u))
          (algebraMap A (AffineCoordinateRing W) a) =
            g (algebraMap A (AffineCoordinateRing W) a)
        rw [AlgHom.commutes, AlgHom.commutes]
      · change f (affineScalingRingHom W u (affineX W)) = g (affineX W)
        rw [affineScalingRingHom_X, map_mul, f.commutes]
        exact hx
    · change f (affineScalingRingHom W u (affineY W)) = g (affineY W)
      rw [affineScalingRingHom_Y, map_mul, f.commutes]
      exact hy
  rw [hg]

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.affineChartInclusion_projectiveScaling
#print axioms VasiuICM.WeierstrassCubic.affineAlgSection_projectiveScaling
#print axioms VasiuICM.WeierstrassCubic.affineAlgSection_projectiveScaling_of_coordinates
