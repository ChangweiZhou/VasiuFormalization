import RequestProject.Vasiu.WeierstrassCubicVariableChangeProjective
import RequestProject.Vasiu.WeierstrassCubicScalingAffineRingBase

/-! # The affine coordinate map induced by the actual variable-change isomorphism -/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

universe u
variable {A : Type u} [CommRing A]
variable (W : WeierstrassCurve A) (v : WeierstrassCurve.VariableChange A)

theorem zChartVariableChangeMap_mk (n : ℕ) (a : CoordinateRing W)
    (ha : a ∈ degree W (n • 1)) :
    zChartVariableChangeMap W v (Away.mk (degree W) (z_mem_degree W) n a ha) =
      Away.mk (degree (v • W)) (z_mem_degree (v • W)) n
        (variableChangeCoordinateEquiv W v a)
        (variableChangeCoordinateEquiv_mem_degree W v ha) :=
  scalingAwayMap_mk W (v • W) (variableChangeCoordinateEquiv W v).toRingEquiv.toRingHom
    (fun _ _ ha => variableChangeCoordinateEquiv_mem_degree W v ha)
    (z W) (z (v • W)) (variableChangeCoordinateEquiv_z W v) (n • 1) ⟨a, ha⟩ n
    (SetLike.pow_mem_graded n (z_mem_degree W))

@[simp] theorem zChartVariableChangeMap_base (a : A) :
    zChartVariableChangeMap W v (zChartBaseMap W a) = zChartBaseMap (v • W) a :=
  scalingAwayMap_fromZeroRingHom W (v • W)
    (variableChangeCoordinateEquiv W v).toRingEquiv.toRingHom
    (fun _ _ ha => variableChangeCoordinateEquiv_mem_degree W v ha)
    (variableChangeCoordinateEquiv_constant W v)
    (z W) (z (v • W)) (variableChangeCoordinateEquiv_z W v) a

/-- The map on actual affine equation quotients, conjugated from the Z-chart map. -/
def affineVariableChangeRingHom : AffineCoordinateRing W →+* AffineCoordinateRing (v • W) :=
  ((chartToAffine (v • W)).comp (zChartVariableChangeMap W v)).comp (affineToChart W)

theorem affineVariableChangeRingHom_apply (a : AffineCoordinateRing W) :
    affineVariableChangeRingHom W v a =
      chartToAffine (v • W) (zChartVariableChangeMap W v (affineToChart W a)) :=
  ScalingRingCompositionCore.comp_three_apply (affineToChart W) (zChartVariableChangeMap W v)
    (chartToAffine (v • W)) a

@[simp] theorem affineVariableChangeRingHom_base (a : A) :
    affineVariableChangeRingHom W v (algebraMap A (AffineCoordinateRing W) a) =
      algebraMap A (AffineCoordinateRing (v • W)) a := by
  rw [affineVariableChangeRingHom_apply, affineToChart_base,
    zChartVariableChangeMap_base, chartToAffine_base]

@[simp] theorem affineVariableChangeRingHom_X :
    affineVariableChangeRingHom W v (affineX W) =
      algebraMap A (AffineCoordinateRing (v • W)) ((v.u : A) ^ 2) * affineX (v • W) +
        algebraMap A (AffineCoordinateRing (v • W)) v.r := by
  simp only [affineVariableChangeRingHom_apply, affineToChart_x, ratio,
    zChartVariableChangeMap_mk, chartToAffine_mk]
  change dehomCubic (v • W)
    (variableChangeCoordinateEquiv W v (quotientMap W (X (0 : Fin 3)))) = _
  rw [variableChangeCoordinateEquiv_x, map_add, map_mul, map_mul,
    scaling_dehomCubic_constant, scaling_dehomCubic_constant, dehomCubic_z]
  simp [dehomCubic_quotientMap, dehomogenize, affineX] <;>
    exact mul_one (algebraMap A (AffineCoordinateRing (v • W)) v.r)

@[simp] theorem affineVariableChangeRingHom_Y :
    affineVariableChangeRingHom W v (affineY W) =
      algebraMap A (AffineCoordinateRing (v • W)) ((v.u : A) ^ 3) * affineY (v • W) +
        algebraMap A (AffineCoordinateRing (v • W)) (v.s * (v.u : A) ^ 2) *
          affineX (v • W) + algebraMap A (AffineCoordinateRing (v • W)) v.t := by
  simp only [affineVariableChangeRingHom_apply, affineToChart_y, ratio,
    zChartVariableChangeMap_mk, chartToAffine_mk]
  change dehomCubic (v • W)
    (variableChangeCoordinateEquiv W v (quotientMap W (X (1 : Fin 3)))) = _
  rw [variableChangeCoordinateEquiv_y]
  simp only [map_add, map_mul, scaling_dehomCubic_constant, dehomCubic_z]
  simp [dehomCubic_quotientMap, dehomogenize, affineX, affineY] <;>
    exact mul_one (algebraMap A (AffineCoordinateRing (v • W)) v.t)

def affineVariableChangeAlgHom :
    AffineCoordinateRing W →ₐ[A] AffineCoordinateRing (v • W) where
  __ := affineVariableChangeRingHom W v
  commutes' := affineVariableChangeRingHom_base W v

theorem affineVariableChangeRingHom_chartToAffine :
    (affineVariableChangeRingHom W v).comp (chartToAffine W) =
      (chartToAffine (v • W)).comp (zChartVariableChangeMap W v) :=
  ScalingRingCompositionCore.comp_three_cancel (chartToAffine W) (affineToChart W)
    (zChartVariableChangeMap W v) (chartToAffine (v • W)) (affineToChart_chartToAffine W)

end VasiuICM.WeierstrassCubic
