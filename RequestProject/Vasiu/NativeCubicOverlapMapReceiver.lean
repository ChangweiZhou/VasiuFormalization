import RequestProject.Vasiu.WeierstrassCubicNativeOverlapRatios
import RequestProject.Vasiu.NativeCubicChartRingHomExt

/-! A literal map from the native product localization, constructed from
compatible normalized coordinates. Used for the filtered/native chart join. -/
noncomputable section
universe u v
open HomogeneousLocalization
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

local instance nativeZYOverlapAlgebra : Algebra (ZChartRing W) (NativeZYOverlapRing W) :=
  (nativeZYOverlapLeft W).toAlgebra

local instance nativeZYOverlapLocalization :
    IsLocalization.Away (ratio W 1) (NativeZYOverlapRing W) := by
  simpa only [Away.isLocalizationElem,pow_one,ratio,y,nativeZYOverlapAlgebra,
    nativeZYOverlapLeft] using!
    (Away.isLocalization_mul (z_mem_degree W) (y_mem_degree W)
      (rfl : z W * y W = z W * y W) (by decide : (1:ℕ) ≠ 0))

variable {C : Type v} [CommRing C] (f : ZChartRing W →+* C)
  (hf : IsUnit (f (ratio W 1)))

def nativeZYOverlapLift : NativeZYOverlapRing W →+* C :=
  IsLocalization.Away.lift (S := NativeZYOverlapRing W) (g := f) (ratio W 1) hf

@[simp] theorem nativeZYOverlapLift_left (x : ZChartRing W) :
    nativeZYOverlapLift W f hf (nativeZYOverlapLeft W x) = f x :=
  IsLocalization.Away.lift_eq (S := NativeZYOverlapRing W) (g := f) (ratio W 1) hf x

variable (g : YChartRing W →+* C)
  (hc : ∀ r, f (zChartBaseMap W r) = g (yChartBaseMap W r))
  (ht : ∀ i : Fin 3, f (ratio W i) = f (ratio W 1) * g (yRatio W i))

include hc ht in
theorem nativeZYOverlapLift_right :
    (nativeZYOverlapLift W f hf).comp (nativeZYOverlapRight W) = g := by
  apply VasiuICM.nativeYChart_ringHom_ext W
  · intro r
    change nativeZYOverlapLift W f hf (nativeZYOverlapRight W (yChartBaseMap W r)) = _
    rw [← nativeZYOverlap_base,nativeZYOverlapLift_left]
    exact hc r
  · change nativeZYOverlapLift W f hf (nativeZYOverlapRight W (yRatio W 0)) = _
    apply hf.mul_left_cancel
    have h := congrArg (nativeZYOverlapLift W f hf) (nativeZYOverlap_ratio_transition W 0)
    simp only [map_mul,nativeZYOverlapLift_left] at h
    exact h.symm.trans (ht 0)
  · change nativeZYOverlapLift W f hf (nativeZYOverlapRight W (yRatio W 2)) = _
    apply hf.mul_left_cancel
    have h := congrArg (nativeZYOverlapLift W f hf) (nativeZYOverlap_ratio_transition W 2)
    simp only [map_mul,nativeZYOverlapLift_left] at h
    exact h.symm.trans (ht 2)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeZYOverlapLift_right
