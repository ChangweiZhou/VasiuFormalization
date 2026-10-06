import RequestProject.Vasiu.WeierstrassCubicCoefficientNaturality
import RequestProject.Vasiu.WeierstrassCubicCoefficientLocalization

/-!
# Coefficient maps on the actual Z- and Y-charts

Changing coefficients induces maps on the standard degree-zero localizations
at Z and Y. These maps preserve the original base maps and coordinate ratios,
and commute with the actual maps to the affine equation quotients.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) (f : A →+* B)

/-- Changing coefficients on the actual standard Z-chart. -/
def zChartCoefficientMap : ZChartRing W →+* ZChartRing (W.map f) :=
  coefficientAway W f (z W) (z (W.map f)) (coordinateCoefficientMap_z W f)

/-- On a canonical Z-chart fraction, only the numerator's coefficients change. -/
@[simp] theorem zChartCoefficientMap_mk (n : ℕ) (a : CoordinateRing W)
    (ha : a ∈ degree W (n • 1)) :
    zChartCoefficientMap W f
      (HomogeneousLocalization.Away.mk (degree W) (z_mem_degree W) n a ha) =
        HomogeneousLocalization.Away.mk (degree (W.map f)) (z_mem_degree (W.map f))
          n (coordinateCoefficientMap W f a)
          (coordinateCoefficientMap_mem_degree W f ha) := by
  exact coefficientAway_mk W f (z W) (z (W.map f))
    (coordinateCoefficientMap_z W f) (n • 1) ⟨a, ha⟩ n
    (SetLike.pow_mem_graded n (z_mem_degree W))

/-- The actual Z-chart coefficient map preserves the given base-ring map. -/
@[simp] theorem zChartCoefficientMap_base (a : A) :
    zChartCoefficientMap W f (zChartBaseMap W a) =
      zChartBaseMap (W.map f) (f a) := by
  exact coefficientAway_fromZeroRingHom W f (z W) (z (W.map f))
    (coordinateCoefficientMap_z W f) a

/-- Every homogeneous coordinate ratio Xi/Z is preserved. -/
@[simp] theorem zChartCoefficientMap_ratio (i : Fin 3) :
    zChartCoefficientMap W f (ratio W i) = ratio (W.map f) i := by
  simp only [ratio, zChartCoefficientMap_mk, coordinateCoefficientMap_coord]

/-- Changing coefficients commutes with the actual Z-chart dehomogenization. -/
theorem zChartCoefficientMap_toAffine :
    (chartToAffine (W.map f)).comp (zChartCoefficientMap W f) =
      (affineCoefficientMap W f).comp (chartToAffine W) := by
  apply RingHom.ext
  intro x
  obtain ⟨n, a, ha, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (degree W) (z_mem_degree W) x
  simp only [RingHom.comp_apply, zChartCoefficientMap_mk, chartToAffine_mk]
  exact (DFunLike.congr_fun (dehomCubic_coefficient W f) a).symm

end VasiuICM.WeierstrassCubic

namespace VasiuICM.WeierstrassCubicYChart

open WeierstrassCubic

universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) (f : A →+* B)

/-- Changing coefficients on the actual standard Y-chart. -/
def yChartCoefficientMap : YChartRing W →+* YChartRing (W.map f) :=
  coefficientAway W f (y W) (y (W.map f)) (coordinateCoefficientMap_coord W f 1)

/-- On a canonical Y-chart fraction, only the numerator's coefficients change. -/
@[simp] theorem yChartCoefficientMap_mk (n : ℕ) (a : CoordinateRing W)
    (ha : a ∈ degree W (n • 1)) :
    yChartCoefficientMap W f
      (HomogeneousLocalization.Away.mk (degree W) (y_mem_degree W) n a ha) =
        HomogeneousLocalization.Away.mk (degree (W.map f)) (y_mem_degree (W.map f))
          n (coordinateCoefficientMap W f a)
          (coordinateCoefficientMap_mem_degree W f ha) := by
  exact coefficientAway_mk W f (y W) (y (W.map f))
    (coordinateCoefficientMap_coord W f 1) (n • 1) ⟨a, ha⟩ n
    (SetLike.pow_mem_graded n (y_mem_degree W))

/-- The actual Y-chart coefficient map preserves the given base-ring map. -/
@[simp] theorem yChartCoefficientMap_base (a : A) :
    yChartCoefficientMap W f (yChartBaseMap W a) =
      yChartBaseMap (W.map f) (f a) := by
  exact coefficientAway_fromZeroRingHom W f (y W) (y (W.map f))
    (coordinateCoefficientMap_coord W f 1) a

/-- Every homogeneous coordinate ratio Xi/Y is preserved. -/
@[simp] theorem yChartCoefficientMap_ratio (i : Fin 3) :
    yChartCoefficientMap W f (yRatio W i) = yRatio (W.map f) i := by
  simp only [yRatio, yChartCoefficientMap_mk, coordinateCoefficientMap_coord]

/-- Changing coefficients commutes with the actual Y-chart dehomogenization. -/
theorem yChartCoefficientMap_toAffine :
    (yChartToAffine (W.map f)).comp (yChartCoefficientMap W f) =
      (yAffineCoefficientMap W f).comp (yChartToAffine W) := by
  apply RingHom.ext
  intro x
  obtain ⟨n, a, ha, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (degree W) (y_mem_degree W) x
  simp only [RingHom.comp_apply, yChartCoefficientMap_mk, yChartToAffine_mk]
  exact (DFunLike.congr_fun (dehomYCubic_coefficient W f) a).symm

end VasiuICM.WeierstrassCubicYChart

#print axioms VasiuICM.WeierstrassCubic.zChartCoefficientMap
#print axioms VasiuICM.WeierstrassCubic.zChartCoefficientMap_mk
#print axioms VasiuICM.WeierstrassCubic.zChartCoefficientMap_base
#print axioms VasiuICM.WeierstrassCubic.zChartCoefficientMap_ratio
#print axioms VasiuICM.WeierstrassCubic.zChartCoefficientMap_toAffine
#print axioms VasiuICM.WeierstrassCubicYChart.yChartCoefficientMap
#print axioms VasiuICM.WeierstrassCubicYChart.yChartCoefficientMap_mk
#print axioms VasiuICM.WeierstrassCubicYChart.yChartCoefficientMap_base
#print axioms VasiuICM.WeierstrassCubicYChart.yChartCoefficientMap_ratio
#print axioms VasiuICM.WeierstrassCubicYChart.yChartCoefficientMap_toAffine
