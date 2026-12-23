import RequestProject.Vasiu.WeierstrassCubicScalingProjective
import RequestProject.Vasiu.WeierstrassCubicScalingYChartRestrictionCore
import RequestProject.Vasiu.StandardModularUniversalYChartInverse

/-!
# Pure scaling on the actual Y-chart

The image denominator `u³Y` is changed back to `Y` by multiplying it by
the homogeneous degree-zero unit `u⁻³`. This is an existing `awayMap`, so
its composite with the image-denominator inclusion is the actual Y-chart
inclusion. No new projective map is introduced.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) (u : Aˣ)

def scalingYInverseCoefficient : CoordinateRing (scalingCurve W u) :=
  quotientMap (scalingCurve W u) (C ((↑u⁻¹ : A) ^ 3))

theorem scalingYInverseCoefficient_mem :
    scalingYInverseCoefficient W u ∈ degree (scalingCurve W u) 0 :=
  (degreeZeroEquiv (scalingCurve W u) ((↑u⁻¹ : A) ^ 3)).property

theorem scalingYDenominator_factor :
    y (scalingCurve W u) =
      scalingCoordinateEquiv W u (y W) * scalingYInverseCoefficient W u := by
  change y (scalingCurve W u) =
    scalingCoordinateEquiv W u (quotientMap W (X (1 : Fin 3))) *
      quotientMap (scalingCurve W u) (C ((↑u⁻¹ : A) ^ 3))
  rw [scalingCoordinateEquiv_y]
  change y (scalingCurve W u) =
    (quotientMap (scalingCurve W u) (C ((u : A) ^ 3)) * y (scalingCurve W u)) *
      quotientMap (scalingCurve W u) (C ((↑u⁻¹ : A) ^ 3))
  rw [mul_right_comm, ← map_mul, ← map_mul, ← mul_pow, Units.mul_inv,
    one_pow, map_one, map_one, one_mul]

def scalingYReset :
    Away (degree (scalingCurve W u)) (scalingCoordinateEquiv W u (y W)) →+*
      YChartRing (scalingCurve W u) :=
  awayMap (degree (scalingCurve W u)) (scalingYInverseCoefficient_mem W u)
    (scalingYDenominator_factor W u)

@[reassoc] theorem scalingYReset_factor :
    Spec.map (CommRingCat.ofHom (scalingYReset W u)) ≫
        Proj.awayι (degree (scalingCurve W u)) (scalingCoordinateEquiv W u (y W))
          (scalingCoordinateEquiv_mem_degree W u (y_mem_degree W)) (by decide) =
      Proj.awayι (degree (scalingCurve W u)) (y (scalingCurve W u))
        (y_mem_degree (scalingCurve W u)) (by decide) :=
  ScalingYChartRestrictionCore.awayMap_awayι_of_degree_zero (degree (scalingCurve W u))
    (scalingCoordinateEquiv W u (y W)) (scalingYInverseCoefficient W u)
    (y (scalingCurve W u)) (scalingCoordinateEquiv_mem_degree W u (y_mem_degree W))
    (scalingYInverseCoefficient_mem W u) (y_mem_degree (scalingCurve W u))
    (scalingYDenominator_factor W u)

private theorem scaledYAwayι_projectiveScaling :
    Proj.awayι (degree (scalingCurve W u)) (scalingCoordinateEquiv W u (y W))
        (scalingCoordinateEquiv_mem_degree W u (y_mem_degree W)) (by decide) ≫
        projectiveScaling W u =
      Spec.map (CommRingCat.ofHom
        (scalingAwayMap W (scalingCurve W u) (scalingCoordinateEquiv W u).toRingEquiv.toRingHom
          (fun _ _ ha => scalingCoordinateEquiv_mem_degree W u ha)
          (y W) (scalingCoordinateEquiv W u (y W)) rfl)) ≫
        Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) := by
  let s : Fin 2 → CoordinateRing W := ![y W, z W]
  let t : Fin 2 → CoordinateRing (scalingCurve W u) :=
    fun i => scalingCoordinateEquiv W u (s i)
  have hs : ∀ i, s i ∈ degree W 1 := by
    intro i
    fin_cases i
    · exact y_mem_degree W
    · exact z_mem_degree W
  have ht : ∀ i, t i ∈ degree (scalingCurve W u) 1 :=
    fun i => scalingCoordinateEquiv_mem_degree W u (hs i)
  have hc : Proj.basicOpen (degree (scalingCurve W u)) (t 0) ⊔
      Proj.basicOpen (degree (scalingCurve W u)) (t 1) = ⊤ := by
    change Proj.basicOpen (degree (scalingCurve W u))
        (scalingCoordinateEquiv W u (y W)) ⊔
      Proj.basicOpen (degree (scalingCurve W u))
        (scalingCoordinateEquiv W u (z W)) = ⊤
    rw [scaling_y_basicOpen, scalingCoordinateEquiv_z, y_z_basicOpen_cover]
  exact ScalingConstruction.chartι_coverMap W (scalingCurve W u)
    (scalingCoordinateEquiv W u).toRingEquiv.toRingHom
    (fun _ _ ha => scalingCoordinateEquiv_mem_degree W u ha)
    s t hs ht (fun _ => rfl) hc 0

/-- Scaling on the genuine degree-zero Y-localization. -/
def yChartScalingMap : YChartRing W →+* YChartRing (scalingCurve W u) :=
  (scalingYReset W u).comp
    (scalingAwayMap W (scalingCurve W u) (scalingCoordinateEquiv W u).toRingEquiv.toRingHom
      (fun _ _ ha => scalingCoordinateEquiv_mem_degree W u ha)
      (y W) (scalingCoordinateEquiv W u (y W)) rfl)

-- Mathlib v4.34: this declaration takes longer to elaborate.
set_option maxHeartbeats 1600000 in
@[reassoc] theorem yAwayι_projectiveScaling :
    Proj.awayι (degree (scalingCurve W u)) (y (scalingCurve W u))
        (y_mem_degree (scalingCurve W u)) (by decide) ≫ projectiveScaling W u =
      Spec.map (CommRingCat.ofHom (yChartScalingMap W u)) ≫
        Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) := by
  rw [← scalingYReset_factor W u, Category.assoc, scaledYAwayι_projectiveScaling,
    ← Category.assoc, ← Spec.map_comp]
  rfl

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.yAwayι_projectiveScaling
