import RequestProject.Vasiu.WeierstrassCubicBase

/-! # Degree-nine substitution on the actual homogeneous fraction rings

A ring substitution sending degree n to degree 9n sends a fraction of equal
degrees to another fraction of equal degrees. This is the local algebra map
needed by the explicit tripling tuple; it is not a global-functions map on
Proj and does not assume a resulting scheme morphism.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open HomogeneousLocalization

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)
variable (φ : CoordinateRing W →+* CoordinateRing W)
  (hφ : ∀ n a, a ∈ degree W n → φ a ∈ degree W (9 * n))

private theorem powers_le_substitution (f : CoordinateRing W) :
    Submonoid.powers f ≤ (Submonoid.powers (φ f)).comap φ := by
  rintro a ⟨n, rfl⟩
  change φ (f ^ n) ∈ Submonoid.powers (φ f)
  rw [map_pow]
  exact ⟨n, rfl⟩

private def triplingFraction (f : CoordinateRing W)
    (x : NumDenSameDeg (degree W) (Submonoid.powers f)) :
    NumDenSameDeg (degree W) (Submonoid.powers (φ f)) :=
  ⟨9 * x.deg, ⟨φ x.num, hφ _ _ x.num.property⟩,
    ⟨φ x.den, hφ _ _ x.den.property⟩, powers_le_substitution W φ f x.den_mem⟩

/-- The genuine map between equal-degree localizations for a degree-nine substitution. -/
def triplingAway (f : CoordinateRing W) :
    Away (degree W) f →+* Away (degree W) (φ f) where
  toFun := Quotient.map' (triplingFraction W φ hφ f) (by
    rintro x y (h : x.embedding = y.embedding)
    change (triplingFraction W φ hφ f x).embedding =
      (triplingFraction W φ hφ f y).embedding
    apply_fun IsLocalization.map (Localization.Away (φ f)) φ
      (powers_le_substitution W φ f) at h
    simpa only [NumDenSameDeg.embedding, Localization.mk_eq_mk',
      IsLocalization.map_mk', triplingFraction] using h)
  map_add' := by
    refine Quotient.ind₂' ?_
    intro x y
    simp only [← mk_add, Quotient.map'_mk'']
    apply congrArg HomogeneousLocalization.mk
    apply NumDenSameDeg.ext
    · simp only [triplingFraction, NumDenSameDeg.deg_add]
      omega
    · simp [triplingFraction]
    · simp [triplingFraction]
  map_mul' := by
    refine Quotient.ind₂' ?_
    intro x y
    simp only [← mk_mul, Quotient.map'_mk'']
    apply congrArg HomogeneousLocalization.mk
    apply NumDenSameDeg.ext
    · simp only [triplingFraction, NumDenSameDeg.deg_mul]
      omega
    · simp [triplingFraction]
    · simp [triplingFraction]
  map_zero' := by
    rw [← mk_zero, Quotient.map'_mk'']
    apply congrArg HomogeneousLocalization.mk
    apply NumDenSameDeg.ext <;> simp [triplingFraction]
  map_one' := by
    rw [← mk_one, Quotient.map'_mk'']
    apply congrArg HomogeneousLocalization.mk
    apply NumDenSameDeg.ext <;> simp [triplingFraction]

theorem triplingAway_mk (f : CoordinateRing W)
    (x : NumDenSameDeg (degree W) (Submonoid.powers f)) :
    triplingAway W φ hφ f (HomogeneousLocalization.mk x) =
      HomogeneousLocalization.mk (𝒜 := degree W) (x := Submonoid.powers (φ f))
        ⟨9 * x.deg, ⟨φ x.num, hφ _ _ x.num.property⟩,
          ⟨φ x.den, hφ _ _ x.den.property⟩, powers_le_substitution W φ f x.den_mem⟩ := rfl

private theorem triplingAway_fraction (f : CoordinateRing W)
    (n : ℕ) (a : degree W n) (i : ℕ) (hi : f ^ i ∈ degree W n) :
    triplingAway W φ hφ f (HomogeneousLocalization.mk ⟨n, a, ⟨f ^ i, hi⟩, ⟨i, rfl⟩⟩) =
      HomogeneousLocalization.mk (𝒜 := degree W) (x := Submonoid.powers (φ f))
        ⟨9 * n, ⟨φ a, hφ n a a.property⟩,
          ⟨(φ f) ^ i, by rw [← map_pow]; exact hφ n _ hi⟩, ⟨i, rfl⟩⟩ := by
  rw [triplingAway_mk]
  apply congrArg HomogeneousLocalization.mk
  apply NumDenSameDeg.ext
  · rfl
  · rfl
  · exact map_pow φ f i

private theorem productChart_fraction {e : ℕ} {f g x : CoordinateRing W}
    (hg : g ∈ degree W e) (hx : x = f * g)
    (n : ℕ) (a : degree W n) (i : ℕ) (hi : f ^ i ∈ degree W n) :
    awayMap (degree W) hg hx
      (HomogeneousLocalization.mk ⟨n, a, ⟨f ^ i, hi⟩, ⟨i, rfl⟩⟩) =
        HomogeneousLocalization.mk (𝒜 := degree W) (x := Submonoid.powers x)
          ⟨n + i • e,
            ⟨(a : CoordinateRing W) * g ^ i,
              SetLike.mul_mem_graded a.property (SetLike.pow_mem_graded i hg)⟩,
            ⟨x ^ i, by
              rw [hx, mul_pow]
              exact SetLike.mul_mem_graded hi (SetLike.pow_mem_graded i hg)⟩,
            ⟨i, rfl⟩⟩ := by
  apply HomogeneousLocalization.val_injective
  exact val_awayMap_mk (degree W) hg hx n a i hi

/-- The degree-nine maps commute with the actual product-chart transitions. -/
theorem triplingAway_comp_awayMap {e : ℕ} (f g x : CoordinateRing W)
    (hg : g ∈ degree W e) (hx : x = f * g) :
    (triplingAway W φ hφ x).comp (awayMap (degree W) hg hx) =
      (awayMap (degree W) (hφ e g hg) (by rw [hx, map_mul])).comp
        (triplingAway W φ hφ f) := by
  apply RingHom.ext
  intro a
  obtain ⟨⟨n, a, ⟨b, hb⟩, i, rfl : _ = b⟩, rfl⟩ :=
    HomogeneousLocalization.mk_surjective a
  simp only [RingHom.comp_apply, productChart_fraction, triplingAway_fraction]
  apply congrArg HomogeneousLocalization.mk
  apply NumDenSameDeg.ext
  · simp only [smul_eq_mul]
    ring
  · simp only [map_mul, map_pow]
  · rfl

/-- Degree-zero coefficients are transported by the actual ring substitution. -/
theorem triplingAway_fromZeroRingHom (f : CoordinateRing W) (a : degree W 0) :
    triplingAway W φ hφ f (fromZeroRingHom (degree W) (Submonoid.powers f) a) =
      fromZeroRingHom (degree W) (Submonoid.powers (φ f))
        ⟨φ a, by simpa only [mul_zero] using! hφ 0 a a.property⟩ := by
  change triplingAway W φ hφ f (HomogeneousLocalization.mk ⟨0, a, 1, one_mem _⟩) = _
  rw [triplingAway_mk]
  apply congrArg HomogeneousLocalization.mk
  apply NumDenSameDeg.ext <;> simp [fromZeroRingHom]

/-- A coefficient-fixing substitution retains the original base map on every chart. -/
theorem triplingAway_comp_coefficients (f : CoordinateRing W)
    (hA : ∀ a : A, φ (algebraMap A (CoordinateRing W) a) =
      algebraMap A (CoordinateRing W) a) :
    (triplingAway W φ hφ f).comp
        ((fromZeroRingHom (degree W) (Submonoid.powers f)).comp
          (degreeZeroEquiv W).toRingHom) =
      (fromZeroRingHom (degree W) (Submonoid.powers (φ f))).comp
        (degreeZeroEquiv W).toRingHom := by
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, triplingAway_fromZeroRingHom]
  congr 1
  apply Subtype.ext
  exact hA a

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.triplingAway
#print axioms VasiuICM.WeierstrassCubic.triplingAway_comp_awayMap
#print axioms VasiuICM.WeierstrassCubic.triplingAway_comp_coefficients
