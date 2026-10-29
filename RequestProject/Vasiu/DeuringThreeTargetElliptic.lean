import RequestProject.Vasiu.DeuringThreeCandidateDiscriminant

/-! The explicitly defined target is elliptic whenever the source is elliptic.
This supplies proper native target geometry, not an isogeny or quotient claim. -/
namespace VasiuICM.DeuringThreeCandidate
variable {R : Type*} [CommRing R] (a b : R)

theorem source_elliptic_units [(sourceCurve a b).IsElliptic] :
    IsUnit b ∧ IsUnit (a ^ 3 - 27 * b) := by
  have h := (sourceCurve a b).isUnit_Δ
  rw [source_discriminant] at h
  obtain ⟨hb, hc⟩ := IsUnit.mul_iff.mp h
  exact ⟨isUnit_of_dvd_unit (dvd_pow_self b (by decide : 3 ≠ 0)) hb, hc⟩

theorem target_isElliptic [(sourceCurve a b).IsElliptic] :
    (targetCurve a b).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, target_discriminant]
  obtain ⟨hb, hc⟩ := source_elliptic_units a b
  exact hb.mul (hc.pow 3)

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.target_isElliptic
