import RequestProject.Reuse.HomogeneousLocalizationMapCompat
import RequestProject.Vasiu.WeierstrassCubicCoefficientMap

/-!
# Coefficient maps on actual homogeneous localizations of the cubic

Changing coefficients induces a map of degree-zero localizations whenever the
source denominator maps to the target denominator. The fraction formula and
compatibility with product-chart transitions hold over arbitrary commutative
rings, without a domain or smoothness hypothesis.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open HomogeneousLocalization

universe u v
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) (f : A →+* B)

private theorem coefficient_powers_le (s : CoordinateRing W)
    (t : CoordinateRing (W.map f)) (hs : coordinateCoefficientMap W f s = t) :
    Submonoid.powers s ≤ (Submonoid.powers t).comap (coordinateCoefficientMap W f) := by
  rintro a ⟨n, rfl⟩
  change coordinateCoefficientMap W f (s ^ n) ∈ Submonoid.powers t
  rw [map_pow, hs]
  exact ⟨n, rfl⟩

/-- The actual homogeneous localization map induced by changing coefficients. -/
def coefficientAway (s : CoordinateRing W) (t : CoordinateRing (W.map f))
    (hs : coordinateCoefficientMap W f s = t) :
    Away (degree W) s →+* Away (degree (W.map f)) t :=
  HomogeneousLocalization.mapV428 (degree W) (degree (W.map f))
    (coordinateCoefficientMap W f) (coefficient_powers_le W f s t hs)
    (fun _ _ hx => coordinateCoefficientMap_mem_degree W f hx)

/-- On a power fraction, the coefficient map acts on the actual numerator. -/
theorem coefficientAway_mk (s : CoordinateRing W) (t : CoordinateRing (W.map f))
    (hs : coordinateCoefficientMap W f s = t)
    (n : ℕ) (a : degree W n) (i : ℕ) (hi : s ^ i ∈ degree W n) :
    coefficientAway W f s t hs
      (HomogeneousLocalization.mk ⟨n, a, ⟨s ^ i, hi⟩, ⟨i, rfl⟩⟩) =
        HomogeneousLocalization.mk (𝒜 := degree (W.map f)) (x := Submonoid.powers t)
          ⟨n, ⟨coordinateCoefficientMap W f a,
            coordinateCoefficientMap_mem_degree W f a.property⟩,
            ⟨t ^ i, by
              simpa only [map_pow, hs] using! coordinateCoefficientMap_mem_degree W f hi⟩,
            ⟨i, rfl⟩⟩ := by
  rw [coefficientAway, HomogeneousLocalization.mapV428, HomogeneousLocalization.map_mk]
  apply congrArg HomogeneousLocalization.mk
  refine NumDenSameDeg.ext (Submonoid.powers t) ?_ ?_ ?_
  · rfl
  · rfl
  · change coordinateCoefficientMap W f (s ^ i) = t ^ i
    rw [map_pow, hs]

/-- On the actual degree-zero coefficients, localization induces the given base map. -/
theorem coefficientAway_fromZeroRingHom (s : CoordinateRing W)
    (t : CoordinateRing (W.map f)) (hs : coordinateCoefficientMap W f s = t) (a : A) :
    coefficientAway W f s t hs
      (fromZeroRingHom (degree W) (Submonoid.powers s) (degreeZeroEquiv W a)) =
        fromZeroRingHom (degree (W.map f)) (Submonoid.powers t)
          (degreeZeroEquiv (W.map f) (f a)) := by
  change coefficientAway W f s t hs
    (HomogeneousLocalization.mk ⟨0, degreeZeroEquiv W a, 1, one_mem _⟩) =
      HomogeneousLocalization.mk (𝒜 := degree (W.map f)) (x := Submonoid.powers t)
        ⟨0, degreeZeroEquiv (W.map f) (f a), 1, one_mem _⟩
  rw [coefficientAway, HomogeneousLocalization.mapV428, HomogeneousLocalization.map_mk]
  apply congrArg HomogeneousLocalization.mk
  refine NumDenSameDeg.ext (Submonoid.powers t) ?_ ?_ ?_
  · rfl
  · exact coordinateCoefficientMap_constant W f a
  · exact map_one (coordinateCoefficientMap W f)

private theorem coefficient_awayMap_mk_fraction {e : ℕ} {s r : CoordinateRing W}
    (hr : r ∈ degree W e) (n : ℕ) (a : degree W n) (i : ℕ)
    (hi : s ^ i ∈ degree W n) :
    awayMap (degree W) hr (rfl : s * r = s * r)
      (HomogeneousLocalization.mk ⟨n, a, ⟨s ^ i, hi⟩, ⟨i, rfl⟩⟩) =
        HomogeneousLocalization.mk (𝒜 := degree W) (x := Submonoid.powers (s * r))
          ⟨n + i • e,
            ⟨(a : CoordinateRing W) * r ^ i,
              SetLike.mul_mem_graded a.property (SetLike.pow_mem_graded i hr)⟩,
            ⟨(s * r) ^ i, by
              rw [mul_pow]
              exact SetLike.mul_mem_graded hi (SetLike.pow_mem_graded i hr)⟩,
            ⟨i, rfl⟩⟩ := by
  apply HomogeneousLocalization.val_injective
  exact val_awayMap_mk (degree W) hr rfl n a i hi

/-- Changing coefficients commutes with the actual transitions to product charts. -/
theorem coefficientAway_comp_awayMap {e : ℕ} (s r : CoordinateRing W)
    (t u : CoordinateRing (W.map f))
    (hs : coordinateCoefficientMap W f s = t)
    (hr : coordinateCoefficientMap W f r = u) (hdeg : r ∈ degree W e) :
    (coefficientAway W f (s * r) (t * u) (by rw [map_mul, hs, hr])).comp
        (awayMap (degree W) hdeg (rfl : s * r = s * r)) =
      (awayMap (degree (W.map f))
        (show u ∈ degree (W.map f) e from by
          simpa only [hr] using! coordinateCoefficientMap_mem_degree W f hdeg)
        (rfl : t * u = t * u)).comp (coefficientAway W f s t hs) := by
  apply RingHom.ext
  intro x
  obtain ⟨⟨n, a, ⟨b, hb⟩, i, rfl : _ = b⟩, rfl⟩ :=
    HomogeneousLocalization.mk_surjective x
  simp only [RingHom.comp_apply, coefficient_awayMap_mk_fraction, coefficientAway_mk]
  apply congrArg HomogeneousLocalization.mk
  refine NumDenSameDeg.ext (Submonoid.powers (t * u)) ?_ ?_ ?_
  · rfl
  · change coordinateCoefficientMap W f ((a : CoordinateRing W) * r ^ i) =
      coordinateCoefficientMap W f a * u ^ i
    rw [map_mul, map_pow, hr]
  · rfl

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.coefficientAway
#print axioms VasiuICM.WeierstrassCubic.coefficientAway_mk
#print axioms VasiuICM.WeierstrassCubic.coefficientAway_fromZeroRingHom
#print axioms VasiuICM.WeierstrassCubic.coefficientAway_comp_awayMap
