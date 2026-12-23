import RequestProject.Vasiu.WeierstrassCubicTriplingCoordinateMap
import Mathlib.RingTheory.Nilpotent.Basic

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! # The multiplicity-one infinity component of the tripling zero fibre

These are the actual Y-chart quotient and the actual target-coordinate ideal,
with the target Y coordinate inverted. All coefficient maps and augmentations
are retained. Only invertibility of 3 is needed for the infinity calculation.
No group law or intrinsic kernel is used.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling

open WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A]

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


/-- Literal quotient of the displayed Z coordinate by the source coordinate v. -/
def hzQuotient (a1 a3 u v : A) : A :=
    ((189 * (a1 ^ 2)) * (u ^ 2 * v ^ 0)) +
    (((162 * (a1 ^ 5)) + (648 * a3 * (a1 ^ 2))) * (u ^ 2 * v ^ 1)) +
    (((12 * (a1 ^ 8)) + (414 * a3 * (a1 ^ 5)) + (1107 * (a1 ^ 2) * (a3 ^ 2))) * (u ^ 2 * v ^ 2)) +
    (((12 * a3 * (a1 ^ 8)) + (414 * (a1 ^ 5) * (a3 ^ 2)) + (1107 * (a1 ^ 2) * (a3 ^ 3))) * (u ^ 2 * v ^ 3)) +
    (((162 * (a1 ^ 5) * (a3 ^ 3)) + (648 * (a1 ^ 2) * (a3 ^ 4))) * (u ^ 2 * v ^ 4)) +
    ((189 * (a1 ^ 2) * (a3 ^ 5)) * (u ^ 2 * v ^ 5)) +
    ((108 * a1) * (u ^ 1 * v ^ 0)) +
    (((306 * (a1 ^ 4)) + (405 * a1 * a3)) * (u ^ 1 * v ^ 1)) +
    (((66 * (a1 ^ 7)) + (810 * a1 * (a3 ^ 2)) + (972 * a3 * (a1 ^ 4))) * (u ^ 1 * v ^ 2)) +
    (((a1 ^ 10) + (123 * a3 * (a1 ^ 7)) + (999 * a1 * (a3 ^ 3)) + (1359 * (a1 ^ 4) * (a3 ^ 2))) * (u ^ 1 * v ^ 3)) +
    (((66 * (a1 ^ 7) * (a3 ^ 2)) + (810 * a1 * (a3 ^ 4)) + (972 * (a1 ^ 4) * (a3 ^ 3))) * (u ^ 1 * v ^ 4)) +
    (((306 * (a1 ^ 4) * (a3 ^ 4)) + (405 * a1 * (a3 ^ 5))) * (u ^ 1 * v ^ 5)) +
    ((108 * a1 * (a3 ^ 6)) * (u ^ 1 * v ^ 6)) +
    (27 * (u ^ 0 * v ^ 0)) +
    (((108 * a3) + (189 * (a1 ^ 3))) * (u ^ 0 * v ^ 1)) +
    (((55 * (a1 ^ 6)) + (243 * (a3 ^ 2)) + (756 * a3 * (a1 ^ 3))) * (u ^ 0 * v ^ 2)) +
    (((a1 ^ 9) + (351 * (a3 ^ 3)) + (156 * a3 * (a1 ^ 6)) + (1350 * (a1 ^ 3) * (a3 ^ 2))) * (u ^ 0 * v ^ 3)) +
    (((351 * (a3 ^ 4)) + (a3 * (a1 ^ 9)) + (156 * (a1 ^ 6) * (a3 ^ 2)) + (1350 * (a1 ^ 3) * (a3 ^ 3))) * (u ^ 0 * v ^ 4)) +
    (((243 * (a3 ^ 5)) + (55 * (a1 ^ 6) * (a3 ^ 3)) + (756 * (a1 ^ 3) * (a3 ^ 4))) * (u ^ 0 * v ^ 5)) +
    (((108 * (a3 ^ 6)) + (189 * (a1 ^ 3) * (a3 ^ 5))) * (u ^ 0 * v ^ 6)) +
    ((27 * (a3 ^ 7)) * (u ^ 0 * v ^ 7))


theorem hz_eq_v_mul (a1 a3 u v : A) :
    hz a1 a3 u 1 v = v * hzQuotient a1 a3 u v := by
  unfold hz hzQuotient
  ring

@[simp] theorem hzQuotient_at_zero (a1 a3 u : A) :
    hzQuotient a1 a3 u 0 = 27 + 108 * a1 * u + 189 * a1 ^ 2 * u ^ 2 := by
  simp [hzQuotient]
  ring

@[simp] theorem map_hzQuotient {S : Type*} [CommRing S] (f : A →+* S)
    (a1 a3 u v : A) :
    f (hzQuotient a1 a3 u v) = hzQuotient (f a1) (f a3) (f u) (f v) := by
  simp [hzQuotient, map_ofNat]

variable (a1 a3 : A)

abbrev TriplingYRing := YAffineRing (curve a1 a3)

local instance : DistribMulAction (TriplingYRing a1 a3) (TriplingYRing a1 a3) :=
  (Semiring.toModule : Module (TriplingYRing a1 a3)
    (TriplingYRing a1 a3)).toDistribMulAction

def triplingYX : TriplingYRing a1 a3 :=
  hx ((algebraMap A (TriplingYRing a1 a3) : A →+* TriplingYRing a1 a3) a1) ((algebraMap A (TriplingYRing a1 a3) : A →+* TriplingYRing a1 a3) a3)
    (affineU (curve a1 a3)) 1 (affineV (curve a1 a3))

def triplingYH : TriplingYRing a1 a3 :=
  hy ((algebraMap A (TriplingYRing a1 a3) : A →+* TriplingYRing a1 a3) a1) ((algebraMap A (TriplingYRing a1 a3) : A →+* TriplingYRing a1 a3) a3)
    (affineU (curve a1 a3)) 1 (affineV (curve a1 a3))

def triplingYZ : TriplingYRing a1 a3 :=
  hz ((algebraMap A (TriplingYRing a1 a3) : A →+* TriplingYRing a1 a3) a1) ((algebraMap A (TriplingYRing a1 a3) : A →+* TriplingYRing a1 a3) a3)
    (affineU (curve a1 a3)) 1 (affineV (curve a1 a3))

def triplingYQ : TriplingYRing a1 a3 :=
  hzQuotient ((algebraMap A (TriplingYRing a1 a3) : A →+* TriplingYRing a1 a3) a1) ((algebraMap A (TriplingYRing a1 a3) : A →+* TriplingYRing a1 a3) a3)
    (affineU (curve a1 a3)) (affineV (curve a1 a3))

theorem triplingYZ_eq :
    triplingYZ a1 a3 = affineV (curve a1 a3) * triplingYQ a1 a3 :=
  hz_eq_v_mul _ _ _ _

/-- The source relation in the existing dehomogenized cubic quotient. -/
theorem triplingY_relation :
    affineV (curve a1 a3) + (algebraMap A (TriplingYRing a1 a3) : A →+* TriplingYRing a1 a3) a1 *
        affineU (curve a1 a3) * affineV (curve a1 a3) +
      (algebraMap A (TriplingYRing a1 a3) : A →+* TriplingYRing a1 a3) a3 * affineV (curve a1 a3) ^ 2 =
        affineU (curve a1 a3) ^ 3 := by
  have h : yQuotientMap (curve a1 a3) (yPolynomial (curve a1 a3)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hp : yPolynomial (curve a1 a3) =
      Polynomial.X + Polynomial.C (Polynomial.C a1 * Polynomial.X) * Polynomial.X +
        Polynomial.C (Polynomial.C a3) * Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3) := by
    simp [yPolynomial, yDehomogenize, WeierstrassCurve.Projective.polynomial, curve]
  rw [hp] at h
  simp only [Polynomial.C_mul, Polynomial.C_pow,
    RingHom.map_add, RingHom.map_mul, RingHom.map_sub,
    map_pow (yQuotientMap (curve a1 a3))] at h
  exact sub_eq_zero.mp h

/-- Maps out of the actual chart ring are determined by coefficients and u,v. -/
theorem triplingY_ringHom_ext {S : Type*} [CommRing S]
    {f g : TriplingYRing a1 a3 →+* S}
    (hc : f.comp (algebraMap A (TriplingYRing a1 a3) : A →+* TriplingYRing a1 a3) = g.comp (algebraMap A (TriplingYRing a1 a3) : A →+* TriplingYRing a1 a3))
    (hu : f (affineU (curve a1 a3)) = g (affineU (curve a1 a3)))
    (hv : f (affineV (curve a1 a3)) = g (affineV (curve a1 a3))) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun hc a
    · exact hu
  · exact hv

@[simp] theorem yAugmentation_triplingYX :
    yAugmentation (curve a1 a3) (triplingYX a1 a3) = 0 := by
  simp [triplingYX]

@[simp] theorem yAugmentation_triplingYH :
    yAugmentation (curve a1 a3) (triplingYH a1 a3) = 1 := by
  simp [triplingYH]

@[simp] theorem yAugmentation_triplingYZ :
    yAugmentation (curve a1 a3) (triplingYZ a1 a3) = 0 := by
  simp [triplingYZ]

@[simp] theorem yAugmentation_triplingYQ :
    yAugmentation (curve a1 a3) (triplingYQ a1 a3) = 27 := by
  simp [triplingYQ]

private theorem cube_zero_of_v_zero {S : Type*} [CommRing S]
    (f : TriplingYRing a1 a3 →+* S) (hv : f (affineV (curve a1 a3)) = 0) :
    f (affineU (curve a1 a3)) ^ 3 = 0 := by
  have h := congrArg f (triplingY_relation a1 a3)
  simpa only [f.map_add, f.map_mul, map_pow f, hv, mul_zero,
    zero_pow (by decide : 2 ≠ 0), add_zero, zero_add] using h.symm

/-- Q is invertible on v=0, including nilpotent points, over every base where 3 is a unit. -/
theorem triplingYQ_isUnit_of_v_zero {S : Type*} [CommRing S]
    (h3 : IsUnit (3 : A)) (f : TriplingYRing a1 a3 →+* S)
    (hv : f (affineV (curve a1 a3)) = 0) : IsUnit (f (triplingYQ a1 a3)) := by
  let b := f ((algebraMap A (TriplingYRing a1 a3) : A →+* TriplingYRing a1 a3) a1)
  let t := f (affineU (curve a1 a3))
  have ht : t ^ 3 = 0 := cube_zero_of_v_zero a1 a3 f hv
  have hn : IsNilpotent (t * (4 * b + 7 * b ^ 2 * t)) := by
    refine ⟨3, ?_⟩
    rw [mul_pow, ht, zero_mul]
  have hc : IsUnit (27 : S) := by
    have hh := (h3.map (f.comp (algebraMap A (TriplingYRing a1 a3)))).pow 3
    have hm : (f.comp (algebraMap A (TriplingYRing a1 a3))) (3 : A) = (3 : S) :=
      map_ofNat _ 3
    rw [hm] at hh
    convert hh using 1 <;> norm_num
  have he : f (triplingYQ a1 a3) = 27 * (1 + t * (4 * b + 7 * b ^ 2 * t)) := by
    simp only [triplingYQ, map_hzQuotient, hv, hzQuotient_at_zero]
    dsimp [t, b]
    ring
  rw [he]
  exact hc.mul hn.isUnit_one_add

/-- Both target-zero equations remove the infinitesimal u direction at infinity. -/
theorem triplingYU_zero_of_X_V_zero {S : Type*} [CommRing S]
    (h3 : IsUnit (3 : A)) (f : TriplingYRing a1 a3 →+* S)
    (hv : f (affineV (curve a1 a3)) = 0) (hx : f (triplingYX a1 a3) = 0) :
    f (affineU (curve a1 a3)) = 0 := by
  have hn : IsNilpotent
      (4 * f ((algebraMap A (TriplingYRing a1 a3) : A →+* TriplingYRing a1 a3) a1) *
        f (affineU (curve a1 a3))) := by
    refine ⟨3, ?_⟩
    rw [mul_pow, cube_zero_of_v_zero a1 a3 f hv, mul_zero]
  have hc : IsUnit (3 : S) := by
    simpa only [RingHom.comp_apply, map_ofNat] using!
      h3.map (f.comp (algebraMap A (TriplingYRing a1 a3)))
  have he : 3 * f (affineU (curve a1 a3)) *
      (4 * f ((algebraMap A (TriplingYRing a1 a3) : A →+* TriplingYRing a1 a3) a1) *
        f (affineU (curve a1 a3)) + 1) = 0 := by
    simpa only [triplingYX, map_hx, map_one, hv, hx_at_z_zero, one_pow, mul_one]
      using hx
  exact hc.mul_right_eq_zero.mp (hn.isUnit_add_one.mul_left_eq_zero.mp he)

/-- The two principal opens D(v), D(Q) cover the actual source Y-chart. -/
theorem triplingYV_Q_span_eq_top (h3 : IsUnit (3 : A)) :
    (Ideal.span {affineV (curve a1 a3), triplingYQ a1 a3} :
      Ideal (TriplingYRing a1 a3)) = ⊤ := by
  let I : Ideal (TriplingYRing a1 a3) :=
    Ideal.span {affineV (curve a1 a3), triplingYQ a1 a3}
  let f := Ideal.Quotient.mk I
  have hv : f (affineV (curve a1 a3)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hq : f (triplingYQ a1 a3) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hu := triplingYQ_isUnit_of_v_zero a1 a3 h3 f hv
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
  have h10 : (1 : TriplingYRing a1 a3 ⧸ I) = 0 := by
    simpa only [hq, zero_mul] using! hw.symm
  apply (Ideal.eq_top_iff_one I).mpr
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [map_one] using! h10

/-- Source Y-chart intersected with the inverse image of the target Y-chart. -/
abbrev TriplingZeroYDomain := Localization.Away (triplingYH a1 a3)

def zeroYMap : TriplingYRing a1 a3 →+* TriplingZeroYDomain a1 a3 := algebraMap _ _

def inverseYH : TriplingZeroYDomain a1 a3 :=
  IsLocalization.Away.invSelf (S := TriplingZeroYDomain a1 a3) (triplingYH a1 a3)

theorem triplingYH_mul_inverseYH :
    zeroYMap a1 a3 (triplingYH a1 a3) * inverseYH a1 a3 = 1 :=
  IsLocalization.Away.mul_invSelf (S := TriplingZeroYDomain a1 a3) _

private theorem inverseYH_isUnit : IsUnit (inverseYH a1 a3) := by
  exact ⟨⟨inverseYH a1 a3, zeroYMap a1 a3 (triplingYH a1 a3),
    by rw [mul_comm]; exact triplingYH_mul_inverseYH a1 a3,
    triplingYH_mul_inverseYH a1 a3⟩, rfl⟩

def zeroYU : TriplingZeroYDomain a1 a3 := zeroYMap a1 a3 (triplingYX a1 a3) * inverseYH a1 a3

def zeroYV : TriplingZeroYDomain a1 a3 := zeroYMap a1 a3 (triplingYZ a1 a3) * inverseYH a1 a3

/-- Both actual target coordinates, rather than just their supports, cut out the fibre. -/
def zeroYIdeal : Ideal (TriplingZeroYDomain a1 a3) := Ideal.span {zeroYU a1 a3, zeroYV a1 a3}

theorem zeroYIdeal_eq_numerators : zeroYIdeal a1 a3 =
    Ideal.span {zeroYMap a1 a3 (triplingYX a1 a3), zeroYMap a1 a3 (triplingYZ a1 a3)} := by
  unfold zeroYIdeal zeroYU zeroYV
  rw [Ideal.span_insert,
    Ideal.span_singleton_mul_right_unit (inverseYH_isUnit a1 a3),
    Ideal.span_singleton_mul_right_unit (inverseYH_isUnit a1 a3), ← Ideal.span_insert]

abbrev TriplingZeroYRing := TriplingZeroYDomain a1 a3 ⧸ zeroYIdeal a1 a3

local instance : DistribMulAction (TriplingZeroYRing a1 a3) (TriplingZeroYRing a1 a3) :=
  (Semiring.toModule : Module (TriplingZeroYRing a1 a3)
    (TriplingZeroYRing a1 a3)).toDistribMulAction

def zeroYQuotient : TriplingZeroYDomain a1 a3 →+* TriplingZeroYRing a1 a3 :=
  Ideal.Quotient.mk (zeroYIdeal a1 a3)

def zeroYFibreSourceMap : TriplingYRing a1 a3 →+* TriplingZeroYRing a1 a3 :=
  (zeroYQuotient a1 a3).comp (zeroYMap a1 a3)

def zeroYFibreU : TriplingZeroYRing a1 a3 := zeroYFibreSourceMap a1 a3 (affineU (curve a1 a3))
def zeroYFibreV : TriplingZeroYRing a1 a3 := zeroYFibreSourceMap a1 a3 (affineV (curve a1 a3))
def zeroYFibreQ : TriplingZeroYRing a1 a3 := zeroYFibreSourceMap a1 a3 (triplingYQ a1 a3)

@[simp] theorem zeroYFibreSourceMap_X : zeroYFibreSourceMap a1 a3 (triplingYX a1 a3) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [zeroYIdeal_eq_numerators]
  exact Ideal.subset_span (by simp)

@[simp] theorem zeroYFibreSourceMap_Z : zeroYFibreSourceMap a1 a3 (triplingYZ a1 a3) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [zeroYIdeal_eq_numerators]
  exact Ideal.subset_span (by simp)

/-- The two opens are disjoint on the zero-fibre ring, scheme-theoretically. -/
theorem zeroYFibreV_mul_Q : zeroYFibreV a1 a3 * zeroYFibreQ a1 a3 = 0 := by
  rw [zeroYFibreV, zeroYFibreQ, ← map_mul, ← triplingYZ_eq, zeroYFibreSourceMap_Z]

/-- The two opens still cover after the actual zero-fibre quotient. -/
theorem zeroYFibreV_Q_span_eq_top (h3 : IsUnit (3 : A)) :
    (Ideal.span {zeroYFibreV a1 a3, zeroYFibreQ a1 a3} :
      Ideal (TriplingZeroYRing a1 a3)) = ⊤ := by
  have hm := congrArg (Ideal.map (zeroYFibreSourceMap a1 a3))
    (triplingYV_Q_span_eq_top a1 a3 h3)
  simpa only [Ideal.map_span, Set.image_pair, Ideal.map_top,
    zeroYFibreV, zeroYFibreQ] using hm

/-- The infinity open of the actual fibre, with its full quotient structure. -/
abbrev TriplingInfinityRing := Localization.Away (zeroYFibreQ a1 a3)

def infinityLocalization : TriplingZeroYRing a1 a3 →+* TriplingInfinityRing a1 a3 := algebraMap _ _

def infinitySourceMap : TriplingYRing a1 a3 →+* TriplingInfinityRing a1 a3 :=
  (infinityLocalization a1 a3).comp (zeroYFibreSourceMap a1 a3)

def infinityBaseMap : A →+* TriplingInfinityRing a1 a3 :=
  (infinitySourceMap a1 a3).comp (algebraMap A (TriplingYRing a1 a3))

@[simp] theorem infinitySourceMap_V :
    infinitySourceMap a1 a3 (affineV (curve a1 a3)) = 0 := by
  have he := congrArg (infinityLocalization a1 a3) (zeroYFibreV_mul_Q a1 a3)
  have hu : IsUnit (infinityLocalization a1 a3 (zeroYFibreQ a1 a3)) :=
    IsLocalization.Away.algebraMap_isUnit _
  exact hu.mul_left_eq_zero.mp (by simpa only [map_mul, map_zero] using! he)

@[simp] theorem infinitySourceMap_U (h3 : IsUnit (3 : A)) :
    infinitySourceMap a1 a3 (affineU (curve a1 a3)) = 0 := by
  apply triplingYU_zero_of_X_V_zero a1 a3 h3 (infinitySourceMap a1 a3)
    (infinitySourceMap_V a1 a3)
  simp [infinitySourceMap]

/-- The existing zero augmentation extends across the actual target-Y localization. -/
def zeroYDomainAugmentation : TriplingZeroYDomain a1 a3 →+* A :=
  IsLocalization.Away.lift (triplingYH a1 a3)
    (g := yAugmentation (curve a1 a3)) (by rw [yAugmentation_triplingYH]; exact isUnit_one)

@[simp] theorem zeroYDomainAugmentation_map (b : TriplingYRing a1 a3) :
    zeroYDomainAugmentation a1 a3 (zeroYMap a1 a3 b) = yAugmentation (curve a1 a3) b :=
  IsLocalization.Away.lift_eq _ _ _

private theorem zeroYIdeal_le_augmentation_ker :
    zeroYIdeal a1 a3 ≤ RingHom.ker (zeroYDomainAugmentation a1 a3) := by
  rw [zeroYIdeal_eq_numerators, Ideal.span_le]
  intro b hb
  rcases hb with rfl | hb
  · change zeroYDomainAugmentation a1 a3 (zeroYMap a1 a3 (triplingYX a1 a3)) = 0
    simp
  · rcases Set.mem_singleton_iff.mp hb with rfl
    change zeroYDomainAugmentation a1 a3 (zeroYMap a1 a3 (triplingYZ a1 a3)) = 0
    simp

/-- Augmentation of the actual zero-fibre quotient. -/
def zeroYAugmentation : TriplingZeroYRing a1 a3 →+* A :=
  Ideal.Quotient.lift (zeroYIdeal a1 a3) (zeroYDomainAugmentation a1 a3)
    (fun _ hb => zeroYIdeal_le_augmentation_ker a1 a3 hb)

@[simp] theorem zeroYAugmentation_quotient (b : TriplingZeroYDomain a1 a3) :
    zeroYAugmentation a1 a3 (zeroYQuotient a1 a3 b) = zeroYDomainAugmentation a1 a3 b := rfl

@[simp] theorem zeroYAugmentation_source (b : TriplingYRing a1 a3) :
    zeroYAugmentation a1 a3 (zeroYFibreSourceMap a1 a3 b) = yAugmentation (curve a1 a3) b := by
  simp [zeroYFibreSourceMap]

@[simp] theorem zeroYAugmentation_Q : zeroYAugmentation a1 a3 (zeroYFibreQ a1 a3) = 27 := by
  simp [zeroYFibreQ]

/-- The infinity augmentation is constructed from the existing zero section. -/
def infinityAugmentation (h3 : IsUnit (3 : A)) : TriplingInfinityRing a1 a3 →+* A :=
  IsLocalization.Away.lift (zeroYFibreQ a1 a3) (g := zeroYAugmentation a1 a3) (by
    rw [zeroYAugmentation_Q]
    convert h3.pow 3 using 1
    norm_num)

@[simp] theorem infinityAugmentation_localization (h3 : IsUnit (3 : A))
    (b : TriplingZeroYRing a1 a3) :
    infinityAugmentation a1 a3 h3 (infinityLocalization a1 a3 b) = zeroYAugmentation a1 a3 b :=
  IsLocalization.Away.lift_eq _ _ _

@[simp] theorem infinityAugmentation_source (h3 : IsUnit (3 : A)) (b : TriplingYRing a1 a3) :
    infinityAugmentation a1 a3 h3 (infinitySourceMap a1 a3 b) = yAugmentation (curve a1 a3) b := by
  simp [infinitySourceMap]

@[simp] theorem infinityAugmentation_base (h3 : IsUnit (3 : A)) (a : A) :
    infinityAugmentation a1 a3 h3 (infinityBaseMap a1 a3 a) = a := by
  simp [infinityBaseMap]

private theorem infinitySourceMap_eq_augmentation (h3 : IsUnit (3 : A)) :
    infinitySourceMap a1 a3 =
      (infinityBaseMap a1 a3).comp (yAugmentation (curve a1 a3)) := by
  apply triplingY_ringHom_ext
  · ext a
    simp [infinityBaseMap]
  · simp [infinitySourceMap_U a1 a3 h3]
  · simp

/-- No infinitesimal thickening remains: augmentation and base map are inverse. -/
theorem infinityBaseMap_comp_augmentation (h3 : IsUnit (3 : A)) :
    (infinityBaseMap a1 a3).comp (infinityAugmentation a1 a3 h3) =
      RingHom.id (TriplingInfinityRing a1 a3) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (zeroYFibreQ a1 a3))
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (triplingYH a1 a3))
  apply RingHom.ext
  intro b
  change infinityBaseMap a1 a3
    (infinityAugmentation a1 a3 h3 (infinitySourceMap a1 a3 b)) = infinitySourceMap a1 a3 b
  rw [infinityAugmentation_source]
  exact (DFunLike.congr_fun (infinitySourceMap_eq_augmentation a1 a3 h3) b).symm

/-- The actual infinity component is precisely the original coefficient ring. -/
def triplingInfinityRingEquiv (h3 : IsUnit (3 : A)) : TriplingInfinityRing a1 a3 ≃+* A where
  toFun := infinityAugmentation a1 a3 h3
  invFun := infinityBaseMap a1 a3
  left_inv := DFunLike.congr_fun (infinityBaseMap_comp_augmentation a1 a3 h3)
  right_inv := infinityAugmentation_base a1 a3 h3
  map_mul' := (infinityAugmentation a1 a3 h3).map_mul
  map_add' := (infinityAugmentation a1 a3 h3).map_add

/-- The equivalence retains the original base map, not an abstract copy of A. -/
@[simp] theorem triplingInfinityRingEquiv_base (h3 : IsUnit (3 : A)) (a : A) :
    triplingInfinityRingEquiv a1 a3 h3 (infinityBaseMap a1 a3 a) = a :=
  infinityAugmentation_base a1 a3 h3 a

/-- Inverting both covering elements gives the zero ring. -/
theorem zeroYFibre_disjoint {S : Type*} [CommRing S]
    (f : TriplingZeroYRing a1 a3 →+* S)
    (hv : IsUnit (f (zeroYFibreV a1 a3))) (hq : IsUnit (f (zeroYFibreQ a1 a3))) :
    (1 : S) = 0 := by
  have he : f (zeroYFibreV a1 a3) * f (zeroYFibreQ a1 a3) = 0 := by
    rw [← map_mul, zeroYFibreV_mul_Q, map_zero]
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp (hv.mul hq)
  simpa only [he, zero_mul] using! hb.symm

/-- Coordinate ring of the literal intersection D(v) ∩ D(Q) in the fibre. -/
abbrev TriplingZeroYOverlapRing := Localization.Away (zeroYFibreV a1 a3 * zeroYFibreQ a1 a3)

/-- That actual localized ring is zero, so the two components have empty intersection. -/
theorem triplingZeroYOverlap_one_eq_zero : (1 : TriplingZeroYOverlapRing a1 a3) = 0 := by
  have hu : IsUnit (algebraMap (TriplingZeroYRing a1 a3)
      (TriplingZeroYOverlapRing a1 a3) (zeroYFibreV a1 a3 * zeroYFibreQ a1 a3)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hz : IsUnit (0 : TriplingZeroYOverlapRing a1 a3) := by
    simpa only [zeroYFibreV_mul_Q, map_zero] using! hu
  obtain ⟨u, hu⟩ := hz
  have h := u.val_inv
  rw [hu, zero_mul] at h
  exact h.symm

end VasiuICM.WeierstrassCubic.Tripling

#print axioms VasiuICM.WeierstrassCubic.Tripling.hz_eq_v_mul
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroYFibreV_Q_span_eq_top
#print axioms VasiuICM.WeierstrassCubic.Tripling.triplingInfinityRingEquiv
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroYFibre_disjoint
