import RequestProject.Vasiu.WeierstrassCubicOriginNeighborhoodGeometry

/-! # The actual origin ideal after principal shrinking

Every permitted principal origin neighbourhood retains the same regular
parameter generator. A separate elementary cancellation lemma shows that
two regular generators of the same principal ideal differ by a unit.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

def originNeighborhoodParameter (s : OriginParameterRing W) : OriginNeighborhoodRing W s :=
  algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s) (originParameterU W)

theorem originNeighborhoodParameter_isRegular (s : OriginParameterRing W) :
    IsRegular (originNeighborhoodParameter W s) := by
  apply isRegular_iff_mem_nonZeroDivisors.mpr
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers s)
    (OriginNeighborhoodRing W s) (originParameterU_isRegular W).mem_nonZeroDivisors

@[simp] theorem originNeighborhoodAugmentation_parameter (s : OriginParameterRing W)
    (hs : IsUnit (originParameterAugmentation W s)) :
    originNeighborhoodAugmentation W s hs (originNeighborhoodParameter W s) = 0 := by
  exact (originNeighborhoodAugmentation_map W s hs (originParameterU W)).trans
    (originParameterAugmentation_U W)

theorem originNeighborhoodAugmentation_ker (s : OriginParameterRing W)
    (hs : IsUnit (originParameterAugmentation W s)) :
    RingHom.ker (originNeighborhoodAugmentation W s hs) =
      Ideal.span ({originNeighborhoodParameter W s} : Set (OriginNeighborhoodRing W s)) := by
  let I : Ideal (OriginNeighborhoodRing W s) := Ideal.span {originNeighborhoodParameter W s}
  apply le_antisymm
  · intro z hz
    change originNeighborhoodAugmentation W s hs z = 0 at hz
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj s z
    have har : originParameterAugmentation W r = 0 := by
      have h := congrArg (originNeighborhoodAugmentation W s hs) hr
      simp only [map_mul, map_pow, originNeighborhoodAugmentation_map, hz, zero_mul] at h
      exact h.symm
    have hrmem : r ∈ Ideal.span ({originParameterU W} : Set (OriginParameterRing W)) := by
      rw [← originParameterAugmentation_ker]
      exact har
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hrmem
    have hri : algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s) r ∈ I := by
      rw [hk, map_mul]
      exact I.mul_mem_right _ (Ideal.subset_span (Set.mem_singleton _))
    have hzi : z * algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s)
        (s ^ n) ∈ I := by rw [map_pow, hr]; exact hri
    have hd : IsUnit (algebraMap (OriginParameterRing W) (OriginNeighborhoodRing W s)
        (s ^ n)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit s).pow n
    obtain ⟨d, hd⟩ := hd
    rw [← hd] at hzi
    simpa only [mul_assoc, Units.mul_inv, mul_one] using! I.mul_mem_right (↑d⁻¹) hzi
  · apply Ideal.span_le.mpr
    intro a ha
    rcases Set.mem_singleton_iff.mp ha with rfl
    exact originNeighborhoodAugmentation_parameter W s hs

/-- Equality of principal ideals gives a unit multiplier when the retained
generator is regular; no domain or reducedness hypothesis is needed. -/
theorem exists_unit_mul_of_regular_span_eq {B : Type*} [CommRing B]
    {u v : B} (hv : IsRegular v)
    (h : Ideal.span ({u} : Set B) = Ideal.span ({v} : Set B)) :
    ∃ a : Bˣ, u = v * a := by
  have hu : u ∈ Ideal.span ({v} : Set B) := by
    rw [← h]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hv' : v ∈ Ideal.span ({u} : Set B) := by
    rw [h]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hu
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hv'
  have hab : a * b = 1 := hv.left (by
    calc
      v * (a * b) = (v * a) * b := (mul_assoc _ _ _).symm
      _ = u * b := by rw [← ha]
      _ = v := hb.symm
      _ = v * 1 := (mul_one _).symm)
  refine ⟨⟨a, b, hab, (mul_comm _ _).trans hab⟩, ?_⟩
  exact ha

end VasiuICM.WeierstrassCubic
