import RequestProject.Vasiu.StandardModularUniversalYChart
import Mathlib.Tactic.Ring

/-! Literal Z/Y overlap of the native homogeneous quotient, with exact
coordinate transitions. This is independent of the filtered chart comparison. -/
noncomputable section
universe u
open HomogeneousLocalization
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

abbrev NativeZYOverlapRing := Away (degree W) (z W * y W)

def nativeZYOverlapLeft : ZChartRing W →+* NativeZYOverlapRing W :=
  awayMap (degree W) (y_mem_degree W) rfl

def nativeZYOverlapRight : YChartRing W →+* NativeZYOverlapRing W :=
  awayMap (degree W) (z_mem_degree W) (mul_comm (z W) (y W))

theorem nativeZYOverlap_ratio_transition (i : Fin 3) :
    nativeZYOverlapLeft W (ratio W i) =
      nativeZYOverlapLeft W (ratio W 1) * nativeZYOverlapRight W (yRatio W i) := by
  apply HomogeneousLocalization.val_injective _
  simp only [nativeZYOverlapLeft,nativeZYOverlapRight,ratio,yRatio,
    awayMap_mk,val_mul,Away.val_mk,Localization.mk_mul,pow_one]
  rw [Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  refine ⟨1,?_⟩
  simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul,SubmonoidClass.coe_pow]
  dsimp only [y,z,coord]
  ring

theorem nativeZYOverlap_base (r : R) :
    nativeZYOverlapLeft W (zChartBaseMap W r) =
      nativeZYOverlapRight W (yChartBaseMap W r) := by
  simp only [nativeZYOverlapLeft,nativeZYOverlapRight,zChartBaseMap,yChartBaseMap,
    RingHom.comp_apply,awayMap_fromZeroRingHom]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeZYOverlap_ratio_transition
#print axioms VasiuICM.WeierstrassCubic.nativeZYOverlap_base
