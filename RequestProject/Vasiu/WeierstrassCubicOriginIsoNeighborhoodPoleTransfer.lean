import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodComparison

/-! # Pole bounds transported by the actual projective isomorphism

The unit comparison of the original parameters transports a regular pole
numerator to the constructed source neighbourhood. The actual affine
comparison identifies the transported function, and explicit denominator
clearing gives its near-origin pole bound.

Source-only: this new module has not yet been compiler-checked.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
universe u
variable {A : Type u} [CommRing A] (W W' : WeierstrassCurve A)

private theorem poleTransfer_cancel_unit_power {R : Type*} [CommRing R]
    (v u a b : R) (hab : a * b = 1) (n : ℕ) :
    v * u ^ n = (v * (u * a) ^ n) * b ^ n := by
  calc
    v * u ^ n = v * u ^ n * (a * b) ^ n := by rw [hab, one_pow, mul_one]
    _ = (v * (u * a) ^ n) * b ^ n := by
      simp only [mul_pow]
      ring

theorem originIsoPuncturedMap_transfers_pole
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W')
    (s : OriginParameterRing W) (hs : IsUnit (originParameterAugmentation W s))
    (f : OriginParameterRing W' →+* OriginNeighborhoodRing W s)
    (hgeom : Spec.map (CommRingCat.ofHom f) ≫ originParameterInclusion W' =
      originNeighborhoodInclusion W s ≫ e.hom)
    (a : (OriginNeighborhoodRing W s)ˣ)
    (ha : f (originParameterU W') = originNeighborhoodParameter W s * a)
    (p : AffineCoordinateRing W') (n : ℕ) (hp : HasOriginPoleAtMost W' p n) :
    HasOriginPoleNear W (affineChartRingHomOfOriginPreservingIso W W' e hO p) n := by
  obtain ⟨b, hb⟩ := hp
  let φ := originIsoPuncturedMap W W' s f a ha
  let q := originPuncturedNeighborhoodMap W s
  let ℓ := originNeighborhoodPuncture W s
  let p₀ := affineChartRingHomOfOriginPreservingIso W W' e hO p
  have haff : φ (puncturedOriginAffine W' p) = q (puncturedOriginAffine W p₀) :=
    RingHom.congr_fun (originIsoPuncturedMap_affine_comp W W' e hO s f hgeom a ha) p
  have hbase : ℓ (originNeighborhoodParameter W s) = q (puncturedOriginU W) :=
    originNeighborhoodPuncture_map W s (originParameterU W)
  have hparam : φ (puncturedOriginU W') = q (puncturedOriginU W) * ℓ (a : OriginNeighborhoodRing W s) := by
    change originIsoPuncturedMap W W' s f a ha
      (puncturedOriginMap W' (originParameterU W')) = _
    rw [originIsoPuncturedMap_map, ha, map_mul]
    change ℓ (originNeighborhoodParameter W s) * ℓ (a : OriginNeighborhoodRing W s) = _
    rw [hbase]
  have hunit : ℓ (a : OriginNeighborhoodRing W s) * ℓ (↑a⁻¹ : OriginNeighborhoodRing W s) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hbmap : φ (puncturedOriginMap W' b) = ℓ (f b) :=
    originIsoPuncturedMap_map W W' s f a ha b
  have hnum : ℓ (f b) = q (puncturedOriginAffine W p₀) *
      (q (puncturedOriginU W) * ℓ (a : OriginNeighborhoodRing W s)) ^ n := by
    have h := congrArg φ hb
    rw [hbmap, map_mul, map_pow, haff, hparam] at h
    exact h
  apply hasOriginPoleNear_of_localized_numerator W s hs p₀ n
    (f b * (↑a⁻¹ : OriginNeighborhoodRing W s) ^ n)
  change q (puncturedOriginAffine W p₀ * puncturedOriginU W ^ n) =
    ℓ (f b * (↑a⁻¹ : OriginNeighborhoodRing W s) ^ n)
  calc
    q (puncturedOriginAffine W p₀ * puncturedOriginU W ^ n) =
        q (puncturedOriginAffine W p₀) * q (puncturedOriginU W) ^ n := by
          rw [map_mul, map_pow]
    _ = (q (puncturedOriginAffine W p₀) *
        (q (puncturedOriginU W) * ℓ (a : OriginNeighborhoodRing W s)) ^ n) *
          ℓ (↑a⁻¹ : OriginNeighborhoodRing W s) ^ n :=
      poleTransfer_cancel_unit_power (q (puncturedOriginAffine W p₀))
        (q (puncturedOriginU W)) (ℓ (a : OriginNeighborhoodRing W s))
        (ℓ (↑a⁻¹ : OriginNeighborhoodRing W s)) hunit n
    _ = ℓ (f b) * ℓ (↑a⁻¹ : OriginNeighborhoodRing W s) ^ n := by rw [← hnum]
    _ = ℓ (f b * (↑a⁻¹ : OriginNeighborhoodRing W s) ^ n) := by rw [map_mul, map_pow]

/-- The arbitrary original origin-preserving isomorphism itself supplies
every local hypothesis needed to transport a pole bound. -/
theorem affineChartRingHomOfOriginPreservingIso_preserves_pole
    (e : projectiveScheme W ≅ projectiveScheme W')
    (hO : yOriginSection W ≫ e.hom = yOriginSection W')
    (p : AffineCoordinateRing W') (n : ℕ) (hp : HasOriginPoleAtMost W' p n) :
    HasOriginPoleNear W (affineChartRingHomOfOriginPreservingIso W W' e hO p) n := by
  obtain ⟨s, hs, f, hgeom, _, _, a, ha⟩ :=
    exists_originNeighborhoodRingHom_parameter_unit_of_originPreservingIso W W' e hO
  have hs' : IsUnit (originParameterAugmentation W s) := by
    rw [hs]
    exact isUnit_one
  exact originIsoPuncturedMap_transfers_pole W W' e hO s hs' f hgeom a ha p n hp

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.originIsoPuncturedMap_transfers_pole
#print axioms VasiuICM.WeierstrassCubic.affineChartRingHomOfOriginPreservingIso_preserves_pole
