import RequestProject.Vasiu.WeierstrassCubicTriplingScheme
import RequestProject.Vasiu.WeierstrassCubicChartInverse

/-! # The actual affine formulas of the constructed projective morphism

On the source Z-chart with ψ inverted, the constructed chart substitution
sends the actual affine coordinates to N/ψ² and Ω/ψ³. The target chart map
is obtained by composing the homogeneous fraction map with dehomogenization
into the actual localization of the affine cubic ring.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling

open AlgebraicGeometry CategoryTheory HomogeneousLocalization TripleFormula

universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)

def affineTriplingPsi : AffineCoordinateRing (curve a1 a3) :=
  psi3 (algebraMap A _ a1) (algebraMap A _ a3) (affineX (curve a1 a3))

def affineTriplingN : AffineCoordinateRing (curve a1 a3) :=
  npoly (algebraMap A _ a1) (algebraMap A _ a3) (affineX (curve a1 a3))

def affineTriplingOmega : AffineCoordinateRing (curve a1 a3) :=
  omegaPoly (algebraMap A _ a1) (algebraMap A _ a3)
    (affineX (curve a1 a3)) (affineY (curve a1 a3))

/-- The actual affine cubic ring with the division polynomial inverted. -/
abbrev TriplingAffineDomain := Localization.Away (affineTriplingPsi a1 a3)

def inversePsi : TriplingAffineDomain a1 a3 :=
  IsLocalization.Away.invSelf (S := TriplingAffineDomain a1 a3) (affineTriplingPsi a1 a3)

theorem psi_mul_inversePsi :
    algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingAffineDomain a1 a3)
      (affineTriplingPsi a1 a3) * inversePsi a1 a3 = 1 :=
  IsLocalization.Away.mul_invSelf (S := TriplingAffineDomain a1 a3) (affineTriplingPsi a1 a3)

private theorem dehomCubic_coord (i : Fin 3) :
    dehomCubic (curve a1 a3) (coord (curve a1 a3) i) =
      (![affineX (curve a1 a3), affineY (curve a1 a3), 1] :
        Fin 3 → AffineCoordinateRing (curve a1 a3)) i := by
  fin_cases i <;> simp [coord, dehomogenize, affineX, affineY]

private theorem dehomCubic_algebraMap (a : A) :
    dehomCubic (curve a1 a3) (algebraMap A (CoordinateRing (curve a1 a3)) a) =
      algebraMap A (AffineCoordinateRing (curve a1 a3)) a := by
  rw [← quotientMap_C a1 a3 a, dehomCubic_quotientMap]
  simp only [dehomogenize, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  have h := (Ideal.Quotient.mkₐ A (affineIdeal (curve a1 a3))).commutes a
  simpa only [Polynomial.algebraMap_apply, Algebra.algebraMap_self] using! h

private theorem affine_cubic_coordinates :
    affineY (curve a1 a3) ^ 2 +
      algebraMap A (AffineCoordinateRing (curve a1 a3)) a1 *
        affineX (curve a1 a3) * affineY (curve a1 a3) +
      algebraMap A (AffineCoordinateRing (curve a1 a3)) a3 *
        affineY (curve a1 a3) = affineX (curve a1 a3) ^ 3 := by
  have h := congrArg (dehomCubic (curve a1 a3)) (coordinate_cubic_relation a1 a3)
  simp only [(dehomCubic (curve a1 a3)).map_add, (dehomCubic (curve a1 a3)).map_mul,
    (dehomCubic (curve a1 a3)).map_pow, dehomCubic_coord, dehomCubic_algebraMap] at h
  change affineY (curve a1 a3) ^ 2 * 1 +
      algebraMap A (AffineCoordinateRing (curve a1 a3)) a1 *
        affineX (curve a1 a3) * affineY (curve a1 a3) * 1 +
      algebraMap A (AffineCoordinateRing (curve a1 a3)) a3 *
        affineY (curve a1 a3) * 1 ^ 2 = affineX (curve a1 a3) ^ 3 at h
  linear_combination h

theorem dehom_triplingCoordinate_x :
    dehomCubic (curve a1 a3)
      (triplingCoordinateHom a1 a3 (coord (curve a1 a3) 0)) =
        affineTriplingN a1 a3 * affineTriplingPsi a1 a3 := by
  rw [triplingCoordinateHom_coord]
  change dehomCubic (curve a1 a3) (quotientMap (curve a1 a3) (HX a1 a3)) = _
  rw [quotientMap_HX, map_hx]
  simp only [dehomCubic_algebraMap, dehomCubic_coord, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  exact hx_affine _ _ _ _ (affine_cubic_coordinates a1 a3)

theorem dehom_triplingCoordinate_y :
    dehomCubic (curve a1 a3)
      (triplingCoordinateHom a1 a3 (coord (curve a1 a3) 1)) =
        affineTriplingOmega a1 a3 := by
  rw [triplingCoordinateHom_coord]
  change dehomCubic (curve a1 a3) (quotientMap (curve a1 a3) (HY a1 a3)) = _
  rw [quotientMap_HY, map_hy]
  simp only [dehomCubic_algebraMap, dehomCubic_coord, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  exact hy_affine _ _ _ _ (affine_cubic_coordinates a1 a3)

theorem dehom_triplingCoordinate_z :
    dehomCubic (curve a1 a3) (triplingCoordinateHom a1 a3 (z (curve a1 a3))) =
      affineTriplingPsi a1 a3 ^ 3 := by
  change dehomCubic (curve a1 a3)
    (triplingCoordinateHom a1 a3 (coord (curve a1 a3) 2)) = _
  rw [triplingCoordinateHom_coord]
  change dehomCubic (curve a1 a3) (quotientMap (curve a1 a3) (HZ a1 a3)) = _
  rw [quotientMap_HZ, map_hz]
  simp only [dehomCubic_algebraMap, dehomCubic_coord, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  exact hz_affine _ _ _ _ (affine_cubic_coordinates a1 a3)

/-- Dehomogenization followed by the actual ψ-localization. -/
def triplingAffineDehom : CoordinateRing (curve a1 a3) →+* TriplingAffineDomain a1 a3 :=
  (algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingAffineDomain a1 a3)).comp
    (dehomCubic (curve a1 a3))

theorem triplingAffineDehom_z :
    triplingAffineDehom a1 a3 (z (curve a1 a3)) = 1 := by
  simp [triplingAffineDehom]

/-- The actual image denominator is invertible, with the displayed inverse. -/
theorem triplingAffineDehom_denominator_inverse :
    triplingAffineDehom a1 a3 (triplingCoordinateHom a1 a3 (z (curve a1 a3))) *
      inversePsi a1 a3 ^ 3 = 1 := by
  rw [triplingAffineDehom, RingHom.comp_apply, dehom_triplingCoordinate_z,
    map_pow, ← mul_pow, psi_mul_inversePsi, one_pow]

private def affineEvaluateAway (f : CoordinateRing (curve a1 a3))
    (v : TriplingAffineDomain a1 a3) (hv : triplingAffineDehom a1 a3 f * v = 1) :
    Away (degree (curve a1 a3)) f →+* TriplingAffineDomain a1 a3 :=
  (Localization.awayLift (triplingAffineDehom a1 a3) f
    ⟨⟨_, v, hv, by simpa only [mul_comm] using! hv⟩, rfl⟩).comp
      (algebraMap (Away (degree (curve a1 a3)) f) (Localization.Away f))

private theorem affineEvaluateAway_mk (f : CoordinateRing (curve a1 a3))
    (v : TriplingAffineDomain a1 a3) (hv : triplingAffineDehom a1 a3 f * v = 1)
    (n : ℕ) (a : degree (curve a1 a3) n) (i : ℕ)
    (hi : f ^ i ∈ degree (curve a1 a3) n) :
    affineEvaluateAway a1 a3 f v hv
      (HomogeneousLocalization.mk ⟨n, a, ⟨f ^ i, hi⟩, ⟨i, rfl⟩⟩) =
        triplingAffineDehom a1 a3 a * v ^ i :=
  Localization.awayLift_mk (triplingAffineDehom a1 a3) f a v hv i

/-- The actual map from the homogeneous φZ-chart into the source affine ψ-localization. -/
def triplingAffineSourceMap :
    Away (degree (curve a1 a3)) (triplingCoordinateHom a1 a3 (z (curve a1 a3))) →+*
      TriplingAffineDomain a1 a3 :=
  affineEvaluateAway a1 a3 (triplingCoordinateHom a1 a3 (z (curve a1 a3)))
    (inversePsi a1 a3 ^ 3) (triplingAffineDehom_denominator_inverse a1 a3)

theorem triplingAffineSourceMap_mk (n : ℕ) (a : CoordinateRing (curve a1 a3))
    (ha : a ∈ degree (curve a1 a3) (n • (9 * 1))) :
    triplingAffineSourceMap a1 a3 (HomogeneousLocalization.Away.mk (degree (curve a1 a3))
      (triplingCoordinate_mem_degree a1 a3 1 _ (z_mem_degree (curve a1 a3))) n a ha) =
        triplingAffineDehom a1 a3 a * (inversePsi a1 a3 ^ 3) ^ n :=
  affineEvaluateAway_mk a1 a3 _ _ _ _ ⟨a, ha⟩ n _

/-- The actual affine pullback, composed from the proved homogeneous chart substitution. -/
def triplingAffinePullback :
    AffineCoordinateRing (curve a1 a3) →+* TriplingAffineDomain a1 a3 :=
  (triplingAffineSourceMap a1 a3).comp
    ((triplingAwayMap a1 a3 (z (curve a1 a3))).comp (affineToChart (curve a1 a3)))

/-- The X pullback is N/ψ² in the actual source affine localization. -/
theorem triplingAffinePullback_x :
    triplingAffinePullback a1 a3 (affineX (curve a1 a3)) =
      algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingAffineDomain a1 a3)
        (affineTriplingN a1 a3) * inversePsi a1 a3 ^ 2 := by
  simp only [triplingAffinePullback, RingHom.comp_apply, affineToChart_x,
    triplingAwayMap_ratio, triplingAffineSourceMap_mk, pow_one]
  rw [triplingAffineDehom, RingHom.comp_apply, dehom_triplingCoordinate_x, map_mul]
  calc
    _ = (algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingAffineDomain a1 a3)
          (affineTriplingN a1 a3) * inversePsi a1 a3 ^ 2) *
        (algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingAffineDomain a1 a3)
          (affineTriplingPsi a1 a3) * inversePsi a1 a3) := by ring
    _ = _ := by rw [psi_mul_inversePsi, mul_one]

/-- The Y pullback is Ω/ψ³ in the actual source affine localization. -/
theorem triplingAffinePullback_y :
    triplingAffinePullback a1 a3 (affineY (curve a1 a3)) =
      algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingAffineDomain a1 a3)
        (affineTriplingOmega a1 a3) * inversePsi a1 a3 ^ 3 := by
  simp only [triplingAffinePullback, RingHom.comp_apply, affineToChart_y,
    triplingAwayMap_ratio, triplingAffineSourceMap_mk, pow_one]
  rw [triplingAffineDehom, RingHom.comp_apply, dehom_triplingCoordinate_y]

private theorem affineDehom_mul_inverse (f g : CoordinateRing (curve a1 a3))
    (v w : TriplingAffineDomain a1 a3)
    (hv : triplingAffineDehom a1 a3 f * v = 1)
    (hw : triplingAffineDehom a1 a3 g * w = 1) :
    triplingAffineDehom a1 a3 (f * g) * (v * w) = 1 := by
  rw [map_mul]
  calc
    _ = (triplingAffineDehom a1 a3 f * v) * (triplingAffineDehom a1 a3 g * w) := by ring
    _ = _ := by rw [hv, hw, one_mul]

private theorem affineEvaluateAway_comp_awayMap {e : ℕ}
    (f g x : CoordinateRing (curve a1 a3)) (v w : TriplingAffineDomain a1 a3)
    (hv : triplingAffineDehom a1 a3 f * v = 1)
    (hw : triplingAffineDehom a1 a3 g * w = 1)
    (hg : g ∈ degree (curve a1 a3) e) (hx : x = f * g) :
    (affineEvaluateAway a1 a3 x (v * w)
      (by rw [hx]; exact affineDehom_mul_inverse a1 a3 f g v w hv hw)).comp
        (awayMap (degree (curve a1 a3)) hg hx) = affineEvaluateAway a1 a3 f v hv := by
  apply RingHom.ext
  intro a
  obtain ⟨⟨n, a, ⟨b, hb⟩, i, rfl : _ = b⟩, rfl⟩ :=
    HomogeneousLocalization.mk_surjective a
  change Localization.awayLift (triplingAffineDehom a1 a3) x
      ⟨⟨_, v * w,
          by rw [hx]; exact affineDehom_mul_inverse a1 a3 f g v w hv hw,
          by rw [mul_comm, hx]; exact affineDehom_mul_inverse a1 a3 f g v w hv hw⟩, rfl⟩
      (awayMap (degree (curve a1 a3)) hg hx
        (HomogeneousLocalization.mk ⟨n, a, ⟨f ^ i, hb⟩, ⟨i, rfl⟩⟩)).val = _
  rw [val_awayMap_mk,
    Localization.awayLift_mk (triplingAffineDehom a1 a3) x
      ((a : CoordinateRing (curve a1 a3)) * g ^ i) (v * w)
      (by rw [hx]; exact affineDehom_mul_inverse a1 a3 f g v w hv hw) i,
    affineEvaluateAway_mk,
    map_mul, map_pow, mul_pow]
  calc
    _ = (triplingAffineDehom a1 a3 a * v ^ i) *
        (triplingAffineDehom a1 a3 g * w) ^ i := by ring
    _ = _ := by rw [hw, one_pow, mul_one]

private def triplingAffineProductMap :
    Away (degree (curve a1 a3))
      (z (curve a1 a3) * triplingCoordinateHom a1 a3 (z (curve a1 a3))) →+*
        TriplingAffineDomain a1 a3 :=
  affineEvaluateAway a1 a3 _ (inversePsi a1 a3 ^ 3) (by
    rw [map_mul, triplingAffineDehom_z, one_mul]
    exact triplingAffineDehom_denominator_inverse a1 a3)

private theorem affineEvaluateAway_z :
    affineEvaluateAway a1 a3 (z (curve a1 a3)) 1
        (by rw [triplingAffineDehom_z, mul_one]) =
      (algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingAffineDomain a1 a3)).comp
        (chartToAffine (curve a1 a3)) := by
  apply RingHom.ext
  intro a
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (degree (curve a1 a3)) (z_mem_degree (curve a1 a3)) a
  rw [RingHom.comp_apply, chartToAffine_mk, HomogeneousLocalization.Away.mk,
    affineEvaluateAway_mk, one_pow, mul_one]
  rfl

private theorem triplingAffineProductMap_comp_z :
    (triplingAffineProductMap a1 a3).comp
      (awayMap (degree (curve a1 a3))
        (triplingCoordinate_mem_degree a1 a3 1 _ (z_mem_degree (curve a1 a3))) rfl) =
      (algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingAffineDomain a1 a3)).comp
        (chartToAffine (curve a1 a3)) := by
  have h := affineEvaluateAway_comp_awayMap a1 a3 (z (curve a1 a3))
    (triplingCoordinateHom a1 a3 (z (curve a1 a3))) _
    1 (inversePsi a1 a3 ^ 3) (by rw [triplingAffineDehom_z, mul_one])
    (triplingAffineDehom_denominator_inverse a1 a3)
    (triplingCoordinate_mem_degree a1 a3 1 _ (z_mem_degree (curve a1 a3))) rfl
  simpa only [one_mul, ← affineEvaluateAway_z] using! h

private theorem triplingAffineProductMap_comp_image_z :
    (triplingAffineProductMap a1 a3).comp
      (awayMap (degree (curve a1 a3)) (z_mem_degree (curve a1 a3))
        (mul_comm (z (curve a1 a3)) (triplingCoordinateHom a1 a3 (z (curve a1 a3))))) =
      triplingAffineSourceMap a1 a3 := by
  have h := affineEvaluateAway_comp_awayMap a1 a3
    (triplingCoordinateHom a1 a3 (z (curve a1 a3))) (z (curve a1 a3)) _
    (inversePsi a1 a3 ^ 3) 1 (triplingAffineDehom_denominator_inverse a1 a3)
    (by rw [triplingAffineDehom_z, mul_one]) (z_mem_degree (curve a1 a3))
    (mul_comm (z (curve a1 a3)) (triplingCoordinateHom a1 a3 (z (curve a1 a3))))
  simpa only [mul_one] using! h

/-- The actual source open is the affine Z-chart with ψ inverted. -/
def triplingAffineSourceι :
    Spec (CommRingCat.of (TriplingAffineDomain a1 a3)) ⟶ projectiveScheme (curve a1 a3) :=
  Spec.map (CommRingCat.ofHom
    ((algebraMap (AffineCoordinateRing (curve a1 a3)) (TriplingAffineDomain a1 a3)).comp
      (chartToAffine (curve a1 a3)))) ≫ zChartInclusion (curve a1 a3)

/-- The explicit fraction evaluator is the same source map on the actual product chart. -/
theorem triplingAffineSourceι_eq_image_z :
    triplingAffineSourceι a1 a3 =
      Spec.map (CommRingCat.ofHom (triplingAffineSourceMap a1 a3)) ≫
        triplingChartι a1 a3 1 := by
  rw [triplingAffineSourceι, ← triplingAffineProductMap_comp_z,
    ← triplingAffineProductMap_comp_image_z]
  change Spec.map (CommRingCat.ofHom
      (awayMap (degree (curve a1 a3))
        (triplingCoordinate_mem_degree a1 a3 1 _ (z_mem_degree (curve a1 a3))) rfl) ≫
        CommRingCat.ofHom (triplingAffineProductMap a1 a3)) ≫
      Proj.awayι (degree (curve a1 a3)) (z (curve a1 a3))
        (z_mem_degree (curve a1 a3)) (by decide) =
    Spec.map (CommRingCat.ofHom
      (awayMap (degree (curve a1 a3)) (z_mem_degree (curve a1 a3))
        (mul_comm (z (curve a1 a3)) (triplingCoordinateHom a1 a3 (z (curve a1 a3))))) ≫
        CommRingCat.ofHom (triplingAffineProductMap a1 a3)) ≫
      Proj.awayι (degree (curve a1 a3)) (triplingCoordinateHom a1 a3 (z (curve a1 a3)))
        (triplingCoordinate_mem_degree a1 a3 1 _ (z_mem_degree (curve a1 a3))) (by decide)
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
/-- The displayed affine pullback is the restriction of the constructed global morphism. -/
@[reassoc] theorem triplingAffineSourceι_projectiveTripling
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    triplingAffineSourceι a1 a3 ≫ projectiveTripling a1 a3 hΔ =
      Spec.map (CommRingCat.ofHom (triplingAffinePullback a1 a3)) ≫
        Spec.map (CommRingCat.ofHom (chartToAffine (curve a1 a3))) ≫
          zChartInclusion (curve a1 a3) := by
  have hcomp : (triplingAffinePullback a1 a3).comp (chartToAffine (curve a1 a3)) =
      (triplingAffineSourceMap a1 a3).comp (triplingAwayMap a1 a3 (z (curve a1 a3))) := by
    ext a
    simp only [triplingAffinePullback, RingHom.comp_apply, affineToChart_chartToAffine]
  rw [triplingAffineSourceι_eq_image_z, Category.assoc, triplingZChartι_projectiveTripling]
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact hcomp.symm

end VasiuICM.WeierstrassCubic.Tripling

#print axioms VasiuICM.WeierstrassCubic.Tripling.triplingAffinePullback
#print axioms VasiuICM.WeierstrassCubic.Tripling.triplingAffinePullback_x
#print axioms VasiuICM.WeierstrassCubic.Tripling.triplingAffinePullback_y
#print axioms VasiuICM.WeierstrassCubic.Tripling.triplingAffineSourceι_projectiveTripling
