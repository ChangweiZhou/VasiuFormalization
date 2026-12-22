import RequestProject.Vasiu.WeierstrassCubicTriplingZeroChart

/-! # The actual target-Y pullback on the Omega source chart

This is the target chart containing zero. Its two coordinates pull back to
N*psi/Omega and psi^3/Omega through the constructed source-open isomorphism,
and the resulting square is the restriction of the actual global morphism.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling
open AlgebraicGeometry CategoryTheory HomogeneousLocalization WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)

def zeroAffineDehom : CoordinateRing (curve a1 a3) →+* TriplingZeroAffineDomain a1 a3 :=
  (zeroAffineMap a1 a3).comp (dehomCubic (curve a1 a3))

theorem zeroAffineDehom_z : zeroAffineDehom a1 a3 (z (curve a1 a3)) = 1 := by
  simp [zeroAffineDehom]

theorem zeroAffineDehom_imageY_inverse :
    zeroAffineDehom a1 a3 (zeroImageY a1 a3) * inverseOmega a1 a3 = 1 := by
  change zeroAffineMap a1 a3 (dehomCubic (curve a1 a3)
    (triplingCoordinateHom a1 a3 (coord (curve a1 a3) 1))) * inverseOmega a1 a3 = 1
  rw [dehom_triplingCoordinate_y, omega_mul_inverseOmega]

private def zeroEvaluateAway (f : CoordinateRing (curve a1 a3))
    (v : TriplingZeroAffineDomain a1 a3) (hv : zeroAffineDehom a1 a3 f * v = 1) :
    Away (degree (curve a1 a3)) f →+* TriplingZeroAffineDomain a1 a3 :=
  (Localization.awayLift (zeroAffineDehom a1 a3) f
    ⟨⟨_, v, hv, by simpa only [mul_comm] using! hv⟩, rfl⟩).comp
      (algebraMap (Away (degree (curve a1 a3)) f) (Localization.Away f))

private theorem zeroEvaluateAway_mk (f : CoordinateRing (curve a1 a3))
    (v : TriplingZeroAffineDomain a1 a3) (hv : zeroAffineDehom a1 a3 f * v = 1)
    (n : ℕ) (a : degree (curve a1 a3) n) (i : ℕ)
    (hi : f ^ i ∈ degree (curve a1 a3) n) :
    zeroEvaluateAway a1 a3 f v hv
      (HomogeneousLocalization.mk ⟨n, a, ⟨f ^ i, hi⟩, ⟨i, rfl⟩⟩) =
        zeroAffineDehom a1 a3 a * v ^ i :=
  Localization.awayLift_mk (zeroAffineDehom a1 a3) f a v hv i

private theorem zeroDehom_mul_inverse (f g : CoordinateRing (curve a1 a3))
    (v w : TriplingZeroAffineDomain a1 a3)
    (hv : zeroAffineDehom a1 a3 f * v = 1)
    (hw : zeroAffineDehom a1 a3 g * w = 1) :
    zeroAffineDehom a1 a3 (f * g) * (v * w) = 1 := by
  rw [map_mul]
  calc
    _ = (zeroAffineDehom a1 a3 f * v) * (zeroAffineDehom a1 a3 g * w) := by ring
    _ = _ := by rw [hv, hw, one_mul]

private theorem zeroEvaluateAway_comp_awayMap {e : ℕ}
    (f g x : CoordinateRing (curve a1 a3)) (v w : TriplingZeroAffineDomain a1 a3)
    (hv : zeroAffineDehom a1 a3 f * v = 1)
    (hw : zeroAffineDehom a1 a3 g * w = 1)
    (hg : g ∈ degree (curve a1 a3) e) (hx : x = f * g) :
    (zeroEvaluateAway a1 a3 x (v * w)
      (by rw [hx]; exact zeroDehom_mul_inverse a1 a3 f g v w hv hw)).comp
        (awayMap (degree (curve a1 a3)) hg hx) = zeroEvaluateAway a1 a3 f v hv := by
  apply RingHom.ext
  intro a
  obtain ⟨⟨n, a, ⟨b, hb⟩, i, rfl : _ = b⟩, rfl⟩ :=
    HomogeneousLocalization.mk_surjective a
  change Localization.awayLift (zeroAffineDehom a1 a3) x
      ⟨⟨_, v * w,
          by rw [hx]; exact zeroDehom_mul_inverse a1 a3 f g v w hv hw,
          by rw [mul_comm, hx]; exact zeroDehom_mul_inverse a1 a3 f g v w hv hw⟩, rfl⟩
      (awayMap (degree (curve a1 a3)) hg hx
        (HomogeneousLocalization.mk ⟨n, a, ⟨f ^ i, hb⟩, ⟨i, rfl⟩⟩)).val = _
  rw [val_awayMap_mk,
    Localization.awayLift_mk (zeroAffineDehom a1 a3) x
      ((a : CoordinateRing (curve a1 a3)) * g ^ i) (v * w)
      (by rw [hx]; exact zeroDehom_mul_inverse a1 a3 f g v w hv hw) i,
    zeroEvaluateAway_mk,
    map_mul, map_pow, mul_pow]
  calc
    _ = (zeroAffineDehom a1 a3 a * v ^ i) *
        (zeroAffineDehom a1 a3 g * w) ^ i := by ring
    _ = _ := by rw [hw, one_pow, mul_one]

private theorem zeroEvaluateAway_z :
    zeroEvaluateAway a1 a3 (z (curve a1 a3)) 1
        (by rw [zeroAffineDehom_z, mul_one]) =
      (algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingZeroAffineDomain a1 a3)).comp
        (chartToAffine (curve a1 a3)) := by
  apply RingHom.ext
  intro a
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (degree (curve a1 a3)) (z_mem_degree (curve a1 a3)) a
  rw [RingHom.comp_apply, chartToAffine_mk, HomogeneousLocalization.Away.mk,
    zeroEvaluateAway_mk, one_pow, mul_one]
  rfl


private def zeroProductEvaluator : ZeroSourceRing a1 a3 →+* TriplingZeroAffineDomain a1 a3 :=
  zeroEvaluateAway a1 a3 _ (inverseOmega a1 a3) (by
    rw [zeroSourceDenom, map_mul, zeroAffineDehom_z, one_mul]
    exact zeroAffineDehom_imageY_inverse a1 a3)

private theorem zeroProductEvaluator_comp_transition :
    (zeroProductEvaluator a1 a3).comp (zeroSourceTransition a1 a3) =
      (zeroAffineMap a1 a3).comp (chartToAffine (curve a1 a3)) := by
  have h := zeroEvaluateAway_comp_awayMap a1 a3 (z (curve a1 a3))
    (zeroImageY a1 a3) (zeroSourceDenom a1 a3) 1 (inverseOmega a1 a3)
    (by rw [zeroAffineDehom_z, mul_one]) (zeroAffineDehom_imageY_inverse a1 a3)
    (zeroImageY_mem a1 a3) rfl
  calc
    _ = zeroEvaluateAway a1 a3 (z (curve a1 a3)) 1
        (by rw [zeroAffineDehom_z, mul_one]) := by
      simpa only [zeroProductEvaluator, zeroSourceTransition, one_mul] using! h
    _ = _ := zeroEvaluateAway_z a1 a3

private theorem zeroProductEvaluator_eq :
    zeroProductEvaluator a1 a3 = (zeroSourceRingEquiv a1 a3).toRingHom := by
  apply zeroSourceRingHom_ext a1 a3
  intro b
  have h := DFunLike.congr_fun (zeroProductEvaluator_comp_transition a1 a3) b
  exact h.trans (zeroSourceRingEquiv_transition a1 a3 b).symm

/-- The genuine transition from the image-Y chart to the proved source overlap. -/
def zeroImageYTransition : Away (degree (curve a1 a3)) (zeroImageY a1 a3) →+*
    ZeroSourceRing a1 a3 :=
  awayMap (degree (curve a1 a3)) (z_mem_degree (curve a1 a3))
    (mul_comm (z (curve a1 a3)) (zeroImageY a1 a3))

def zeroYSourceMap : Away (degree (curve a1 a3)) (zeroImageY a1 a3) →+*
    TriplingZeroAffineDomain a1 a3 :=
  (zeroSourceRingEquiv a1 a3).toRingHom.comp (zeroImageYTransition a1 a3)

private theorem zeroYSourceMap_eq_evaluate :
    zeroYSourceMap a1 a3 = zeroEvaluateAway a1 a3 (zeroImageY a1 a3)
      (inverseOmega a1 a3) (zeroAffineDehom_imageY_inverse a1 a3) := by
  have h := zeroEvaluateAway_comp_awayMap a1 a3 (zeroImageY a1 a3)
    (z (curve a1 a3)) (zeroSourceDenom a1 a3) (inverseOmega a1 a3) 1
    (zeroAffineDehom_imageY_inverse a1 a3) (by rw [zeroAffineDehom_z, mul_one])
    (z_mem_degree (curve a1 a3)) (mul_comm _ _)
  rw [zeroYSourceMap, ← zeroProductEvaluator_eq]
  simpa only [mul_one, zeroImageYTransition] using! h

/-- The actual target-Y coordinate ring pullback. -/
def zeroTargetYPullback : YAffineRing (curve a1 a3) →+* TriplingZeroAffineDomain a1 a3 :=
  (zeroYSourceMap a1 a3).comp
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

private theorem zeroTargetYPullback_ratio (i : Fin 3) :
    zeroYSourceMap a1 a3
      (triplingAwayMap a1 a3 (y (curve a1 a3)) (yRatio (curve a1 a3) i)) =
    zeroAffineDehom a1 a3 (triplingCoordinateHom a1 a3 (coord (curve a1 a3) i)) *
      inverseOmega a1 a3 := by
  rw [zeroYSourceMap_eq_evaluate, triplingAwayMap_yRatio]
  have h := zeroEvaluateAway_mk a1 a3 (zeroImageY a1 a3) (inverseOmega a1 a3)
    (zeroAffineDehom_imageY_inverse a1 a3) 9
    ⟨triplingCoordinateHom a1 a3 (coord (curve a1 a3) i),
      triplingCoordinate_mem_degree a1 a3 1 _ (coord_mem_degree (curve a1 a3) i)⟩
    1 (by simpa only [pow_one] using! zeroImageY_mem a1 a3)
  simpa only [HomogeneousLocalization.Away.mk, pow_one] using! h

/-- Both target-zero coordinates are computed from the actual chart pullback. -/
theorem zeroTargetYPullback_u :
    zeroTargetYPullback a1 a3 (affineU (curve a1 a3)) = zeroAffineU a1 a3 := by
  change zeroYSourceMap a1 a3 (triplingAwayMap a1 a3 (y (curve a1 a3))
    (yAffineToChart (curve a1 a3) (affineU (curve a1 a3)))) = _
  rw [yAffineToChart_x, zeroTargetYPullback_ratio]
  change zeroAffineMap a1 a3 (dehomCubic (curve a1 a3)
    (triplingCoordinateHom a1 a3 (coord (curve a1 a3) 0))) * inverseOmega a1 a3 = _
  rw [dehom_triplingCoordinate_x]
  rfl

theorem zeroTargetYPullback_v :
    zeroTargetYPullback a1 a3 (affineV (curve a1 a3)) = zeroAffineV a1 a3 := by
  change zeroYSourceMap a1 a3 (triplingAwayMap a1 a3 (y (curve a1 a3))
    (yAffineToChart (curve a1 a3) (affineV (curve a1 a3)))) = _
  rw [yAffineToChart_y, zeroTargetYPullback_ratio]
  change zeroAffineMap a1 a3 (dehomCubic (curve a1 a3)
    (triplingCoordinateHom a1 a3 (z (curve a1 a3)))) * inverseOmega a1 a3 = _
  rw [dehom_triplingCoordinate_z]
  rfl

/-- The actual affine target-Y chart inclusion. -/
def zeroTargetYι : Spec (CommRingCat.of (YAffineRing (curve a1 a3))) ⟶
    projectiveScheme (curve a1 a3) :=
  Spec.map (CommRingCat.ofHom (yChartToAffine (curve a1 a3))) ≫
    Proj.awayι (degree (curve a1 a3)) (y (curve a1 a3))
      (y_mem_degree (curve a1 a3)) (by decide)

/-- The Omega-chart map is the actual target-Y restriction of the global morphism. -/
@[reassoc] theorem zeroSourceι_projectiveTripling
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    zeroSourceι a1 a3 ≫ projectiveTripling a1 a3 hΔ =
      Spec.map (CommRingCat.ofHom (zeroTargetYPullback a1 a3)) ≫ zeroTargetYι a1 a3 := by
  have hsource : zeroSourceι a1 a3 =
      Spec.map (CommRingCat.ofHom (zeroYSourceMap a1 a3)) ≫ triplingChartι a1 a3 0 := by
    rw [zeroSourceι, zeroYSourceMap]
    change _ = Spec.map (CommRingCat.ofHom (zeroImageYTransition a1 a3) ≫
      CommRingCat.ofHom (zeroSourceRingEquiv a1 a3).toRingHom) ≫ _
    rw [Spec.map_comp, Category.assoc]
    change _ = Spec.map (CommRingCat.ofHom (zeroSourceRingEquiv a1 a3).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (awayMap (degree (curve a1 a3))
        (z_mem_degree (curve a1 a3))
        (mul_comm (z (curve a1 a3)) (zeroImageY a1 a3)))) ≫
      Proj.awayι (degree (curve a1 a3)) (zeroImageY a1 a3)
        (zeroImageY_mem a1 a3) (by decide)
    rw [Proj.SpecMap_awayMap_awayι]
  have hcomp : (zeroTargetYPullback a1 a3).comp (yChartToAffine (curve a1 a3)) =
      (zeroYSourceMap a1 a3).comp (triplingAwayMap a1 a3 (y (curve a1 a3))) := by
    apply RingHom.ext
    intro b
    change zeroYSourceMap a1 a3 (triplingAwayMap a1 a3 (y (curve a1 a3))
      (yAffineToChart (curve a1 a3) (yChartToAffine (curve a1 a3) b))) = _
    rw [yAffineToChart_yChartToAffine]
    rfl
  rw [hsource, Category.assoc, triplingChartι_projectiveTripling]
  change Spec.map (CommRingCat.ofHom (zeroYSourceMap a1 a3)) ≫
      Spec.map (CommRingCat.ofHom (triplingAwayMap a1 a3 (y (curve a1 a3)))) ≫
        Proj.awayι (degree (curve a1 a3)) (y (curve a1 a3))
          (y_mem_degree (curve a1 a3)) (by decide) = _
  rw [zeroTargetYι, ← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact hcomp.symm

end VasiuICM.WeierstrassCubic.Tripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroTargetYPullback_u
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroTargetYPullback_v
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroSourceι_projectiveTripling
