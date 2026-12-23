import RequestProject.Vasiu.WeierstrassCubicScalingYChart
import RequestProject.Vasiu.WeierstrassCubicBothInfinityChart

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! # The projective scaling isomorphism preserves the actual origin section -/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) (u : Aˣ)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


/-- The actual Y-equation quotient map obtained from the homogeneous chart map. -/
def yAffineScalingMap : YAffineRing W →+* YAffineRing (scalingCurve W u) :=
  ((yChartToAffine (scalingCurve W u)).comp (yChartScalingMap W u)).comp
    (yAffineToChart W)

@[simp] theorem yAffineScalingMap_base (a : A) :
    yAffineScalingMap W u ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
      (algebraMap A (YAffineRing (scalingCurve W u)) : A →+* YAffineRing (scalingCurve W u)) a := by
  simp only [yAffineScalingMap, RingHom.comp_apply, yAffineToChart_base,
    yChartScalingMap_base, yChartToAffine_base]

@[simp] theorem yAffineScalingMap_U :
    yAffineScalingMap W u (affineU W) =
      (algebraMap A (YAffineRing (scalingCurve W u)) : A →+* YAffineRing (scalingCurve W u)) ((u : A) ^ 2) *
        affineU (scalingCurve W u) *
        (algebraMap A (YAffineRing (scalingCurve W u)) : A →+* YAffineRing (scalingCurve W u)) ((↑u⁻¹ : A) ^ 3) := by
  simp only [yAffineScalingMap, RingHom.comp_apply, yAffineToChart_x,
    yChartScalingMap_dehom_x]

@[simp] theorem yAffineScalingMap_V :
    yAffineScalingMap W u (affineV W) =
      affineV (scalingCurve W u) *
        (algebraMap A (YAffineRing (scalingCurve W u)) : A →+* YAffineRing (scalingCurve W u)) ((↑u⁻¹ : A) ^ 3) := by
  simp only [yAffineScalingMap, RingHom.comp_apply, yAffineToChart_y,
    yChartScalingMap_dehom_z]

theorem yAffineScalingMap_chartToAffine :
    (yAffineScalingMap W u).comp (yChartToAffine W) =
      (yChartToAffine (scalingCurve W u)).comp (yChartScalingMap W u) := by
  ext a
  simp only [yAffineScalingMap, RingHom.comp_apply, yAffineToChart_yChartToAffine]

private theorem inputYChartInclusion_eq_away (V : WeierstrassCurve A) :
    inputYChartInclusion V =
      Spec.map (CommRingCat.ofHom (yChartToAffine V)) ≫
        Proj.awayι (degree V) (y V) (y_mem_degree V) (by decide) := by
  simp only [inputYChartInclusion, yChartIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rfl

@[reassoc] theorem inputYChartInclusion_projectiveScaling :
    inputYChartInclusion (scalingCurve W u) ≫ projectiveScaling W u =
      Spec.map (CommRingCat.ofHom (yAffineScalingMap W u)) ≫ inputYChartInclusion W := by
  rw [inputYChartInclusion_eq_away, Category.assoc, yAwayι_projectiveScaling,
    inputYChartInclusion_eq_away, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (yAffineScalingMap_chartToAffine W u).symm

theorem yOriginRingHom_scaling :
    (yOriginRingHom (scalingCurve W u)).comp (yAffineScalingMap W u) = yOriginRingHom W := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change yOriginRingHom (scalingCurve W u)
        (yAffineScalingMap W u ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) =
          yOriginRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)
      rw [yAffineScalingMap_base, yOriginRingHom_base, yOriginRingHom_base]
    · change yOriginRingHom (scalingCurve W u) (yAffineScalingMap W u (affineU W)) =
        yOriginRingHom W (affineU W)
      simp only [yAffineScalingMap_U, map_mul, yOriginRingHom_U, mul_zero, zero_mul]
  · change yOriginRingHom (scalingCurve W u) (yAffineScalingMap W u (affineV W)) =
      yOriginRingHom W (affineV W)
    simp only [yAffineScalingMap_V, map_mul, yOriginRingHom_V, zero_mul]

/-- The actual distinguished section at infinity is carried to the actual origin. -/
@[reassoc] theorem projectiveScaling_origin :
    yOriginSection (scalingCurve W u) ≫ projectiveScaling W u = yOriginSection W := by
  rw [yOriginSection, Category.assoc, inputYChartInclusion_projectiveScaling,
    ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
      ((yOriginRingHom (scalingCurve W u)).comp (yAffineScalingMap W u))) ≫ _ = _
  rw [yOriginRingHom_scaling]
  rfl

@[reassoc] theorem projectiveScalingInv_origin :
    yOriginSection W ≫ projectiveScalingInv W u = yOriginSection (scalingCurve W u) := by
  rw [← projectiveScaling_origin W u, Category.assoc, projectiveScaling_hom_inv_id,
    Category.comp_id]

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.projectiveScaling_origin
#print axioms VasiuICM.WeierstrassCubic.projectiveScalingInv_origin
