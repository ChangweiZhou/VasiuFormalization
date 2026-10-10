import RequestProject.Vasiu.WeierstrassCubicOriginNeighborhoodGeometry

/-! # Clearing a pole bound proved on a further localized puncture

A regular numerator on an actual principal origin neighbourhood determines
the near-origin pole predicate after restriction to its puncture. The proof
clears the two localization denominators explicitly, so the extra
denominator need not be a non-zero-divisor.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

abbrev OriginPuncturedNeighborhoodRing (s : OriginParameterRing W) :=
  Localization.Away (puncturedOriginMap W s)

def originPuncturedNeighborhoodMap (s : OriginParameterRing W) :
    PuncturedOriginRing W →+* OriginPuncturedNeighborhoodRing W s := algebraMap _ _

def originNeighborhoodPuncture (s : OriginParameterRing W) :
    OriginNeighborhoodRing W s →+* OriginPuncturedNeighborhoodRing W s :=
  IsLocalization.Away.lift s
    (show IsUnit (((originPuncturedNeighborhoodMap W s).comp (puncturedOriginMap W)) s) from
      IsLocalization.Away.algebraMap_isUnit (puncturedOriginMap W s))

@[simp] theorem originNeighborhoodPuncture_map (s a : OriginParameterRing W) :
    originNeighborhoodPuncture W s
      (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s) a) =
      originPuncturedNeighborhoodMap W s (puncturedOriginMap W a) :=
  IsLocalization.Away.lift_eq _ _ _

theorem hasOriginPoleNear_of_localized_numerator
    (s : OriginParameterRing W) (hs : IsUnit (originParameterAugmentation W s))
    (f : AffineCoordinateRing W) (n : ℕ) (b : OriginNeighborhoodRing W s)
    (hb : originPuncturedNeighborhoodMap W s
        (puncturedOriginAffine W f * puncturedOriginU W ^ n) =
      originNeighborhoodPuncture W s b) :
    HasOriginPoleNear W f n := by
  obtain ⟨m, r, hr⟩ := IsLocalization.Away.surj s b
  have heq : originPuncturedNeighborhoodMap W s
      ((puncturedOriginAffine W f * puncturedOriginU W ^ n) *
        puncturedOriginMap W s ^ m) =
      originPuncturedNeighborhoodMap W s (puncturedOriginMap W r) := by
    have h := congrArg (originNeighborhoodPuncture W s) hr
    rw [map_mul, map_pow, originNeighborhoodPuncture_map,
      originNeighborhoodPuncture_map] at h
    rw [map_mul, map_pow, hb]
    exact h
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (puncturedOriginMap W s) heq
  refine ⟨s ^ (k + m), s ^ k * r, ?_, ?_⟩
  · rw [map_pow]
    exact hs.pow (k + m)
  · rw [map_mul, map_pow, map_pow]
    calc
      puncturedOriginMap W s ^ k * puncturedOriginMap W r =
          puncturedOriginMap W s ^ k *
            ((puncturedOriginAffine W f * puncturedOriginU W ^ n) *
              puncturedOriginMap W s ^ m) := hk.symm
      _ = puncturedOriginMap W s ^ (k + m) *
          (puncturedOriginAffine W f * puncturedOriginU W ^ n) := by
        rw [pow_add]
        ring

end VasiuICM.WeierstrassCubic
