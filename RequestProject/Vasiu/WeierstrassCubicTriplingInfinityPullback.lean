import RequestProject.Vasiu.WeierstrassCubicTriplingInfinityChart
import RequestProject.Vasiu.WeierstrassCubicTriplingZeroPullback

/-! # The actual tripling pullback on the source Y-overlap

The constructed D_+(Y*phi(Y)) chart maps to the target Y-chart by the actual
tripling substitution. Its two zero coordinates are the numerators used in
the checked infinity-fibre algebra, divided by the genuine image H.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling
open AlgebraicGeometry CategoryTheory HomogeneousLocalization WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)

private theorem dehomY_base (a : A) :
    dehomYCubic (curve a1 a3) (algebraMap A (CoordinateRing (curve a1 a3)) a) =
      (algebraMap A (TriplingYRing a1 a3) : A →+* TriplingYRing a1 a3) a := by
  rw [← quotientMap_C a1 a3 a, dehomYCubic_quotientMap]
  simp only [yDehomogenize, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  have h := (Ideal.Quotient.mkₐ A (yIdeal (curve a1 a3))).commutes a
  simpa only [Polynomial.algebraMap_apply, Algebra.algebraMap_self] using! h

private theorem dehomY_coord (i : Fin 3) :
    dehomYCubic (curve a1 a3) (coord (curve a1 a3) i) =
      (![affineU (curve a1 a3), 1, affineV (curve a1 a3)] : Fin 3 → TriplingYRing a1 a3) i := by
  fin_cases i <;> simp [coord, yDehomogenize, affineU, affineV]

theorem dehomY_triplingCoordinate_x :
    dehomYCubic (curve a1 a3) (triplingCoordinateHom a1 a3 (coord (curve a1 a3) 0)) =
      triplingYX a1 a3 := by
  rw [triplingCoordinateHom_coord]
  change dehomYCubic (curve a1 a3) (quotientMap (curve a1 a3) (HX a1 a3)) = _
  rw [quotientMap_HX, map_hx]
  simp only [dehomY_base, dehomY_coord]
  rfl

theorem dehomY_triplingCoordinate_y :
    dehomYCubic (curve a1 a3) (triplingCoordinateHom a1 a3 (coord (curve a1 a3) 1)) =
      triplingYH a1 a3 := dehomYCubic_zeroImageY a1 a3

theorem dehomY_triplingCoordinate_z :
    dehomYCubic (curve a1 a3) (triplingCoordinateHom a1 a3 (coord (curve a1 a3) 2)) =
      triplingYZ a1 a3 := by
  rw [triplingCoordinateHom_coord]
  change dehomYCubic (curve a1 a3) (quotientMap (curve a1 a3) (HZ a1 a3)) = _
  rw [quotientMap_HZ, map_hz]
  simp only [dehomY_base, dehomY_coord]
  rfl

def infinityChartDehom : CoordinateRing (curve a1 a3) →+* TriplingZeroYDomain a1 a3 :=
  (zeroYMap a1 a3).comp (dehomYCubic (curve a1 a3))

theorem infinityChartDehom_z : infinityChartDehom a1 a3 (y (curve a1 a3)) = 1 := by
  simp [infinityChartDehom]

theorem infinityChartDehom_imageY_inverse :
    infinityChartDehom a1 a3 (zeroImageY a1 a3) * inverseYH a1 a3 = 1 := by
  change zeroYMap a1 a3 (dehomYCubic (curve a1 a3)
    (triplingCoordinateHom a1 a3 (coord (curve a1 a3) 1))) * inverseYH a1 a3 = 1
  rw [dehomY_triplingCoordinate_y, triplingYH_mul_inverseYH]

private def infinityEvaluateAway (f : CoordinateRing (curve a1 a3))
    (v : TriplingZeroYDomain a1 a3) (hv : infinityChartDehom a1 a3 f * v = 1) :
    Away (degree (curve a1 a3)) f →+* TriplingZeroYDomain a1 a3 :=
  (Localization.awayLift (infinityChartDehom a1 a3) f
    ⟨⟨_, v, hv, by simpa only [mul_comm] using! hv⟩, rfl⟩).comp
      (algebraMap (Away (degree (curve a1 a3)) f) (Localization.Away f))

private theorem infinityEvaluateAway_mk (f : CoordinateRing (curve a1 a3))
    (v : TriplingZeroYDomain a1 a3) (hv : infinityChartDehom a1 a3 f * v = 1)
    (n : ℕ) (a : degree (curve a1 a3) n) (i : ℕ)
    (hi : f ^ i ∈ degree (curve a1 a3) n) :
    infinityEvaluateAway a1 a3 f v hv
      (HomogeneousLocalization.mk ⟨n, a, ⟨f ^ i, hi⟩, ⟨i, rfl⟩⟩) =
        infinityChartDehom a1 a3 a * v ^ i :=
  Localization.awayLift_mk (infinityChartDehom a1 a3) f a v hv i

private theorem infinityDehom_mul_inverse (f g : CoordinateRing (curve a1 a3))
    (v w : TriplingZeroYDomain a1 a3)
    (hv : infinityChartDehom a1 a3 f * v = 1)
    (hw : infinityChartDehom a1 a3 g * w = 1) :
    infinityChartDehom a1 a3 (f * g) * (v * w) = 1 := by
  rw [map_mul]
  calc
    _ = (infinityChartDehom a1 a3 f * v) * (infinityChartDehom a1 a3 g * w) := by ring
    _ = _ := by rw [hv, hw, one_mul]

private theorem infinityEvaluateAway_comp_awayMap {e : ℕ}
    (f g x : CoordinateRing (curve a1 a3)) (v w : TriplingZeroYDomain a1 a3)
    (hv : infinityChartDehom a1 a3 f * v = 1)
    (hw : infinityChartDehom a1 a3 g * w = 1)
    (hg : g ∈ degree (curve a1 a3) e) (hx : x = f * g) :
    (infinityEvaluateAway a1 a3 x (v * w)
      (by rw [hx]; exact infinityDehom_mul_inverse a1 a3 f g v w hv hw)).comp
        (awayMap (degree (curve a1 a3)) hg hx) = infinityEvaluateAway a1 a3 f v hv := by
  apply RingHom.ext
  intro a
  obtain ⟨⟨n, a, ⟨b, hb⟩, i, rfl : _ = b⟩, rfl⟩ :=
    HomogeneousLocalization.mk_surjective a
  change Localization.awayLift (infinityChartDehom a1 a3) x
      ⟨⟨_, v * w,
          by rw [hx]; exact infinityDehom_mul_inverse a1 a3 f g v w hv hw,
          by rw [mul_comm, hx]; exact infinityDehom_mul_inverse a1 a3 f g v w hv hw⟩, rfl⟩
      (awayMap (degree (curve a1 a3)) hg hx
        (HomogeneousLocalization.mk ⟨n, a, ⟨f ^ i, hb⟩, ⟨i, rfl⟩⟩)).val = _
  rw [val_awayMap_mk,
    Localization.awayLift_mk (infinityChartDehom a1 a3) x
      ((a : CoordinateRing (curve a1 a3)) * g ^ i) (v * w)
      (by rw [hx]; exact infinityDehom_mul_inverse a1 a3 f g v w hv hw) i,
    infinityEvaluateAway_mk,
    map_mul, map_pow, mul_pow]
  calc
    _ = (infinityChartDehom a1 a3 a * v ^ i) *
        (infinityChartDehom a1 a3 g * w) ^ i := by ring
    _ = _ := by rw [hw, one_pow, mul_one]

private theorem infinityEvaluateAway_z :
    infinityEvaluateAway a1 a3 (y (curve a1 a3)) 1
        (by rw [infinityChartDehom_z, mul_one]) =
      (algebraMap (TriplingYRing a1 a3) (TriplingZeroYDomain a1 a3)).comp
        (yChartToAffine (curve a1 a3)) := by
  apply RingHom.ext
  intro a
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (degree (curve a1 a3)) (y_mem_degree (curve a1 a3)) a
  rw [RingHom.comp_apply, yChartToAffine_mk, HomogeneousLocalization.Away.mk,
    infinityEvaluateAway_mk, one_pow, mul_one]
  rfl


private def infinityProductEvaluator : InfinityChartRing a1 a3 →+* TriplingZeroYDomain a1 a3 :=
  infinityEvaluateAway a1 a3 _ (inverseYH a1 a3) (by
    rw [infinityChartDenom, map_mul, infinityChartDehom_z, one_mul]
    exact infinityChartDehom_imageY_inverse a1 a3)

private theorem infinityProductEvaluator_comp_transition :
    (infinityProductEvaluator a1 a3).comp (infinityChartTransition a1 a3) =
      (zeroYMap a1 a3).comp (yChartToAffine (curve a1 a3)) := by
  have h := infinityEvaluateAway_comp_awayMap a1 a3 (y (curve a1 a3))
    (zeroImageY a1 a3) (infinityChartDenom a1 a3) 1 (inverseYH a1 a3)
    (by rw [infinityChartDehom_z, mul_one]) (infinityChartDehom_imageY_inverse a1 a3)
    (zeroImageY_mem a1 a3) rfl
  calc
    _ = infinityEvaluateAway a1 a3 (y (curve a1 a3)) 1
        (by rw [infinityChartDehom_z, mul_one]) := by
      simpa only [infinityProductEvaluator, infinityChartTransition, one_mul] using! h
    _ = _ := infinityEvaluateAway_z a1 a3

private theorem infinityProductEvaluator_eq :
    infinityProductEvaluator a1 a3 = (infinityChartRingEquiv a1 a3).toRingHom := by
  apply infinityChartRingHom_ext a1 a3
  intro b
  have h := DFunLike.congr_fun (infinityProductEvaluator_comp_transition a1 a3) b
  exact h.trans (infinityChartRingEquiv_transition a1 a3 b).symm

/-- The genuine transition from the image-Y chart to the proved source overlap. -/
def infinityImageYTransition : Away (degree (curve a1 a3)) (zeroImageY a1 a3) →+*
    InfinityChartRing a1 a3 :=
  awayMap (degree (curve a1 a3)) (y_mem_degree (curve a1 a3))
    (mul_comm (y (curve a1 a3)) (zeroImageY a1 a3))

def infinityYChartMap : Away (degree (curve a1 a3)) (zeroImageY a1 a3) →+*
    TriplingZeroYDomain a1 a3 :=
  (infinityChartRingEquiv a1 a3).toRingHom.comp (infinityImageYTransition a1 a3)

private theorem infinityYChartMap_eq_evaluate :
    infinityYChartMap a1 a3 = infinityEvaluateAway a1 a3 (zeroImageY a1 a3)
      (inverseYH a1 a3) (infinityChartDehom_imageY_inverse a1 a3) := by
  have h := infinityEvaluateAway_comp_awayMap a1 a3 (zeroImageY a1 a3)
    (y (curve a1 a3)) (infinityChartDenom a1 a3) (inverseYH a1 a3) 1
    (infinityChartDehom_imageY_inverse a1 a3) (by rw [infinityChartDehom_z, mul_one])
    (y_mem_degree (curve a1 a3)) (mul_comm _ _)
  rw [infinityYChartMap, ← infinityProductEvaluator_eq]
  simpa only [mul_one, infinityImageYTransition] using! h

/-- The actual target-Y coordinate ring pullback. -/
def infinityTargetYPullback : YAffineRing (curve a1 a3) →+* TriplingZeroYDomain a1 a3 :=
  (infinityYChartMap a1 a3).comp
    ((triplingAwayMap a1 a3 (y (curve a1 a3))).comp (yAffineToChart (curve a1 a3)))

private theorem triplingAwayMap_yRatio (i : Fin 3) :
    triplingAwayMap a1 a3 (y (curve a1 a3)) (yRatio (curve a1 a3) i) =
      HomogeneousLocalization.Away.mk (degree (curve a1 a3))
        (triplingCoordinate_mem_degree a1 a3 1 _ (y_mem_degree (curve a1 a3)))
        1 (triplingCoordinateHom a1 a3 (coord (curve a1 a3) i))
        (by simpa using! (triplingCoordinate_mem_degree a1 a3 1 _
          (coord_mem_degree (curve a1 a3) i))) := by
  apply congrArg HomogeneousLocalization.mk
  apply NumDenSameDeg.ext
  · rfl
  · rfl
  · exact map_pow (triplingCoordinateHom a1 a3).toRingHom _ _

private theorem infinityTargetYPullback_ratio (i : Fin 3) :
    infinityYChartMap a1 a3
      (triplingAwayMap a1 a3 (y (curve a1 a3)) (yRatio (curve a1 a3) i)) =
    infinityChartDehom a1 a3 (triplingCoordinateHom a1 a3 (coord (curve a1 a3) i)) *
      inverseYH a1 a3 := by
  rw [infinityYChartMap_eq_evaluate, triplingAwayMap_yRatio]
  have h := infinityEvaluateAway_mk a1 a3 (zeroImageY a1 a3) (inverseYH a1 a3)
    (infinityChartDehom_imageY_inverse a1 a3) 9
    ⟨triplingCoordinateHom a1 a3 (coord (curve a1 a3) i),
      triplingCoordinate_mem_degree a1 a3 1 _ (coord_mem_degree (curve a1 a3) i)⟩
    1 (by simpa only [pow_one] using! zeroImageY_mem a1 a3)
  simpa only [HomogeneousLocalization.Away.mk, pow_one] using! h

/-- Both target-zero coordinates are computed from the actual chart pullback. -/
theorem infinityTargetYPullback_u :
    infinityTargetYPullback a1 a3 (affineU (curve a1 a3)) = zeroYU a1 a3 := by
  change infinityYChartMap a1 a3 (triplingAwayMap a1 a3 (y (curve a1 a3))
    (yAffineToChart (curve a1 a3) (affineU (curve a1 a3)))) = _
  rw [yAffineToChart_x, infinityTargetYPullback_ratio]
  change zeroYMap a1 a3 (dehomYCubic (curve a1 a3)
    (triplingCoordinateHom a1 a3 (coord (curve a1 a3) 0))) * inverseYH a1 a3 = _
  rw [dehomY_triplingCoordinate_x]
  rfl

theorem infinityTargetYPullback_v :
    infinityTargetYPullback a1 a3 (affineV (curve a1 a3)) = zeroYV a1 a3 := by
  change infinityYChartMap a1 a3 (triplingAwayMap a1 a3 (y (curve a1 a3))
    (yAffineToChart (curve a1 a3) (affineV (curve a1 a3)))) = _
  rw [yAffineToChart_y, infinityTargetYPullback_ratio]
  change zeroYMap a1 a3 (dehomYCubic (curve a1 a3)
    (triplingCoordinateHom a1 a3 (coord (curve a1 a3) 2))) * inverseYH a1 a3 = _
  rw [dehomY_triplingCoordinate_z]
  rfl

/-- The actual source-Y overlap map is the actual target-Y restriction of the global morphism. -/
@[reassoc] theorem infinityChartι_projectiveTripling
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    infinityChartι a1 a3 ≫ projectiveTripling a1 a3 hΔ =
      Spec.map (CommRingCat.ofHom (infinityTargetYPullback a1 a3)) ≫ zeroTargetYι a1 a3 := by
  have hsource : infinityChartι a1 a3 =
      Spec.map (CommRingCat.ofHom (infinityYChartMap a1 a3)) ≫ triplingChartι a1 a3 0 := by
    rw [infinityChartι, infinityYChartMap]
    change _ = Spec.map (CommRingCat.ofHom (infinityImageYTransition a1 a3) ≫
      CommRingCat.ofHom (infinityChartRingEquiv a1 a3).toRingHom) ≫ _
    rw [Spec.map_comp, Category.assoc]
    change _ = Spec.map (CommRingCat.ofHom (infinityChartRingEquiv a1 a3).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (awayMap (degree (curve a1 a3))
        (y_mem_degree (curve a1 a3))
        (mul_comm (y (curve a1 a3)) (zeroImageY a1 a3)))) ≫
      Proj.awayι (degree (curve a1 a3)) (zeroImageY a1 a3)
        (zeroImageY_mem a1 a3) (by decide)
    rw [Proj.SpecMap_awayMap_awayι]
  have hcomp : (infinityTargetYPullback a1 a3).comp (yChartToAffine (curve a1 a3)) =
      (infinityYChartMap a1 a3).comp (triplingAwayMap a1 a3 (y (curve a1 a3))) := by
    apply RingHom.ext
    intro b
    change infinityYChartMap a1 a3 (triplingAwayMap a1 a3 (y (curve a1 a3))
      (yAffineToChart (curve a1 a3) (yChartToAffine (curve a1 a3) b))) = _
    rw [yAffineToChart_yChartToAffine]
    rfl
  rw [hsource, Category.assoc, triplingChartι_projectiveTripling]
  change Spec.map (CommRingCat.ofHom (infinityYChartMap a1 a3)) ≫
      Spec.map (CommRingCat.ofHom (triplingAwayMap a1 a3 (y (curve a1 a3)))) ≫
        Proj.awayι (degree (curve a1 a3)) (y (curve a1 a3))
          (y_mem_degree (curve a1 a3)) (by decide) = _
  rw [zeroTargetYι, ← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact hcomp.symm

end VasiuICM.WeierstrassCubic.Tripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.infinityTargetYPullback_u
#print axioms VasiuICM.WeierstrassCubic.Tripling.infinityTargetYPullback_v
#print axioms VasiuICM.WeierstrassCubic.Tripling.infinityChartι_projectiveTripling
