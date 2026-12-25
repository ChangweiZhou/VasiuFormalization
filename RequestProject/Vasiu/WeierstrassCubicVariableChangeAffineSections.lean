import RequestProject.Vasiu.WeierstrassCubicVariableChangeAffineRing
import RequestProject.Vasiu.WeierstrassCubicAffineSectionAddition

set_option backward.isDefEq.respectTransparency false

/-! # Exact marked-section transport under actual projective variable changes -/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

universe u
variable {A : Type u} [CommRing A]
variable (W : WeierstrassCurve A) (v : WeierstrassCurve.VariableChange A)

@[reassoc] theorem affineChartInclusion_projectiveVariableChange :
    affineChartInclusion (v • W) ≫ projectiveVariableChange W v =
      Spec.map (CommRingCat.ofHom (affineVariableChangeRingHom W v)) ≫
        affineChartInclusion W := by
  change (Spec.map (CommRingCat.ofHom (chartToAffine (v • W))) ≫
      Proj.awayι (degree (v • W)) (z (v • W)) (z_mem_degree (v • W)) (by decide)) ≫
        projectiveVariableChange W v = _
  rw [Category.assoc, zAwayι_projectiveVariableChange, ← Category.assoc]
  change _ = Spec.map (CommRingCat.ofHom (affineVariableChangeRingHom W v)) ≫
    (Spec.map (CommRingCat.ofHom (chartToAffine W)) ≫
      Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide))
  rw [← Category.assoc]
  congr 1
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (affineVariableChangeRingHom_chartToAffine W v).symm

@[reassoc] theorem affineAlgSection_projectiveVariableChange
    (f : AffineCoordinateRing (v • W) →ₐ[A] A) :
    affineAlgSection (v • W) f ≫ projectiveVariableChange W v =
      affineAlgSection W (f.comp (affineVariableChangeAlgHom W v)) := by
  rw [affineAlgSection, Category.assoc, affineChartInclusion_projectiveVariableChange,
    ← Category.assoc, ← Spec.map_comp]
  rfl

/-- Coordinate formulas identify the transported original scheme sections. -/
@[reassoc] theorem affineAlgSection_projectiveVariableChange_of_coordinates
    (f : AffineCoordinateRing (v • W) →ₐ[A] A)
    (g : AffineCoordinateRing W →ₐ[A] A)
    (hx : (v.u : A) ^ 2 * f (affineX (v • W)) + v.r = g (affineX W))
    (hy : (v.u : A) ^ 3 * f (affineY (v • W)) +
      (v.s * (v.u : A) ^ 2) * f (affineX (v • W)) + v.t = g (affineY W)) :
    affineAlgSection (v • W) f ≫ projectiveVariableChange W v = affineAlgSection W g := by
  rw [affineAlgSection_projectiveVariableChange]
  have hg : f.comp (affineVariableChangeAlgHom W v) = g := by
    apply AlgHom.toRingHom_injective
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        change (f.comp (affineVariableChangeAlgHom W v))
          (algebraMap A (AffineCoordinateRing W) a) =
            g (algebraMap A (AffineCoordinateRing W) a)
        rw [AlgHom.commutes, AlgHom.commutes]
      · change f (affineVariableChangeRingHom W v (affineX W)) = g (affineX W)
        rw [affineVariableChangeRingHom_X, map_add, map_mul, f.commutes, f.commutes]
        exact hx
    · change f (affineVariableChangeRingHom W v (affineY W)) = g (affineY W)
      rw [affineVariableChangeRingHom_Y]
      simpa only [map_add, map_mul, f.commutes, Algebra.algebraMap_self,
        RingHom.id_apply] using hy
  rw [hg]

end VasiuICM.WeierstrassCubic
