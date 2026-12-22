import RequestProject.Reuse.HomogeneousLocalizationMapCompat
import RequestProject.Vasiu.WeierstrassCubicNegationAlgebra

/-! # Negation on the fixed homogeneous charts of the actual cubic

The actual coordinate involution induces an involution on a homogeneous
localization whenever its denominator is fixed. These maps fix the original
coefficients and commute with the actual transitions to product charts.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open HomogeneousLocalization

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

private theorem neg_powers_le (f : CoordinateRing W)
    (hfix : negCoordinateEquiv W f = f) :
    Submonoid.powers f ≤ (Submonoid.powers f).comap
      (negCoordinateEquiv W).toRingHom := by
  rintro a ⟨n, rfl⟩
  change negCoordinateEquiv W (f ^ n) ∈ Submonoid.powers f
  rw [map_pow, hfix]
  exact ⟨n, rfl⟩

/-- Negation on an actual homogeneous chart with fixed denominator. -/
def negAway (f : CoordinateRing W) (hfix : negCoordinateEquiv W f = f) :
    Away (degree W) f →+* Away (degree W) f :=
  HomogeneousLocalization.mapV428 (degree W) (degree W)
    (negCoordinateEquiv W).toRingHom (neg_powers_le W f hfix)
    (negCoordinate_mem_degree W)

/-- On a fraction with power denominator, negation changes only the numerator. -/
theorem negAway_mk (f : CoordinateRing W) (hfix : negCoordinateEquiv W f = f)
    (n : ℕ) (a : degree W n) (i : ℕ) (hi : f ^ i ∈ degree W n) :
    negAway W f hfix (HomogeneousLocalization.mk ⟨n, a, ⟨f ^ i, hi⟩, ⟨i, rfl⟩⟩) =
      HomogeneousLocalization.mk (𝒜 := degree W) (x := Submonoid.powers f)
        ⟨n, ⟨negCoordinateEquiv W a, negCoordinate_mem_degree W n a a.property⟩,
          ⟨f ^ i, hi⟩, ⟨i, rfl⟩⟩ := by
  rw [negAway, HomogeneousLocalization.mapV428, HomogeneousLocalization.map_mk]
  apply congrArg HomogeneousLocalization.mk
  refine NumDenSameDeg.ext (Submonoid.powers f) ?_ ?_ ?_
  · rfl
  · rfl
  · change negCoordinateEquiv W (f ^ i) = f ^ i
    rw [map_pow, hfix]

theorem negAway_involutive (f : CoordinateRing W)
    (hfix : negCoordinateEquiv W f = f) : Function.Involutive (negAway W f hfix) := by
  intro x
  obtain ⟨⟨n, a, ⟨b, hb⟩, i, rfl : _ = b⟩, rfl⟩ :=
    HomogeneousLocalization.mk_surjective x
  rw [negAway_mk, negAway_mk]
  apply congrArg HomogeneousLocalization.mk
  refine NumDenSameDeg.ext (Submonoid.powers f) ?_ ?_ ?_
  · rfl
  · exact negCoordinateHom_involutive W a
  · rfl

theorem negAway_comp_self (f : CoordinateRing W)
    (hfix : negCoordinateEquiv W f = f) :
    (negAway W f hfix).comp (negAway W f hfix) = RingHom.id _ := by
  apply RingHom.ext
  intro x
  exact negAway_involutive W f hfix x

private theorem neg_degreeZero (a : degree W 0) :
    negCoordinateEquiv W a = a := by
  obtain ⟨a, rfl⟩ := (degreeZeroEquiv W).surjective a
  exact (negCoordinateEquiv W).commutes a

/-- Each local negation fixes the degree-zero coefficients. -/
theorem negAway_fromZeroRingHom (f : CoordinateRing W)
    (hfix : negCoordinateEquiv W f = f) (a : degree W 0) :
    negAway W f hfix (fromZeroRingHom (degree W) (Submonoid.powers f) a) =
      fromZeroRingHom (degree W) (Submonoid.powers f) a := by
  change negAway W f hfix
    (HomogeneousLocalization.mk ⟨0, a, 1, one_mem _⟩) =
      HomogeneousLocalization.mk (𝒜 := degree W) (x := Submonoid.powers f)
        ⟨0, a, 1, one_mem _⟩
  rw [negAway, HomogeneousLocalization.mapV428, HomogeneousLocalization.map_mk]
  apply congrArg HomogeneousLocalization.mk
  refine NumDenSameDeg.ext (Submonoid.powers f) ?_ ?_ ?_
  · rfl
  · exact neg_degreeZero W a
  · exact map_one (negCoordinateEquiv W)

theorem negAway_comp_fromZeroRingHom (f : CoordinateRing W)
    (hfix : negCoordinateEquiv W f = f) :
    (negAway W f hfix).comp (fromZeroRingHom (degree W) (Submonoid.powers f)) =
      fromZeroRingHom (degree W) (Submonoid.powers f) := by
  apply RingHom.ext
  intro a
  exact negAway_fromZeroRingHom W f hfix a

private theorem awayMap_mk_fraction {e : ℕ} {f g : CoordinateRing W}
    (hg : g ∈ degree W e) (n : ℕ) (a : degree W n) (i : ℕ)
    (hi : f ^ i ∈ degree W n) :
    awayMap (degree W) hg (rfl : f * g = f * g)
      (HomogeneousLocalization.mk ⟨n, a, ⟨f ^ i, hi⟩, ⟨i, rfl⟩⟩) =
        HomogeneousLocalization.mk (𝒜 := degree W) (x := Submonoid.powers (f * g))
          ⟨n + i • e,
            ⟨(a : CoordinateRing W) * g ^ i,
              SetLike.mul_mem_graded a.property (SetLike.pow_mem_graded i hg)⟩,
            ⟨(f * g) ^ i, by
              rw [mul_pow]
              exact SetLike.mul_mem_graded hi (SetLike.pow_mem_graded i hg)⟩,
            ⟨i, rfl⟩⟩ := by
  apply HomogeneousLocalization.val_injective
  exact val_awayMap_mk (degree W) hg rfl n a i hi

/-- The actual chart transitions intertwine the local coordinate involutions. -/
theorem negAway_comp_awayMap {e : ℕ} (f g : CoordinateRing W)
    (hf : negCoordinateEquiv W f = f) (hg : negCoordinateEquiv W g = g)
    (hdeg : g ∈ degree W e) :
    (negAway W (f * g) (by rw [map_mul, hf, hg])).comp
        (awayMap (degree W) hdeg (rfl : f * g = f * g)) =
      (awayMap (degree W) hdeg (rfl : f * g = f * g)).comp (negAway W f hf) := by
  apply RingHom.ext
  intro x
  obtain ⟨⟨n, a, ⟨b, hb⟩, i, rfl : _ = b⟩, rfl⟩ :=
    HomogeneousLocalization.mk_surjective x
  simp only [RingHom.comp_apply, awayMap_mk_fraction, negAway_mk]
  apply congrArg HomogeneousLocalization.mk
  refine NumDenSameDeg.ext (Submonoid.powers (f * g)) ?_ ?_ ?_
  · rfl
  · change negCoordinateEquiv W ((a : CoordinateRing W) * g ^ i) =
      negCoordinateEquiv W a * g ^ i
    rw [map_mul, map_pow, hg]
  · rfl

/-- Compatibility with a product chart presented by an explicit equality. -/
theorem negAway_comp_awayMap_of_eq {e : ℕ} (f g x : CoordinateRing W)
    (hf : negCoordinateEquiv W f = f) (hg : negCoordinateEquiv W g = g)
    (hfixx : negCoordinateEquiv W x = x) (hdeg : g ∈ degree W e)
    (hx : x = f * g) :
    (negAway W x hfixx).comp (awayMap (degree W) hdeg hx) =
      (awayMap (degree W) hdeg hx).comp (negAway W f hf) := by
  subst x
  exact negAway_comp_awayMap W f g hf hg hdeg

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.negAway_involutive
#print axioms VasiuICM.WeierstrassCubic.negAway_comp_fromZeroRingHom
#print axioms VasiuICM.WeierstrassCubic.negAway_comp_awayMap
#print axioms VasiuICM.WeierstrassCubic.negAway_comp_awayMap_of_eq
