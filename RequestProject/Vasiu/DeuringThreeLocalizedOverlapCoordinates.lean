import RequestProject.Vasiu.DeuringThreeLocalizedEvaluationLaws

/-! Actual evaluated target overlap from separately checked localized laws. -/
noncomputable section
universe u
namespace VasiuICM.DeuringThreeCandidate
variable {R F : Type u} [CommRing R] [CommRing F] (a b : R)

theorem localizedOverlap_output_coordinates
    (fz : LocalizedSource a b →+* F) (fy : LocalizedOrigin a b →+* F)
    (hb : ∀ r : R, fz (localizedBase a b r) = fy (originLocalizedBase a b r))
    (hx : fz (localizedX a b) * fy (originLocalizedV a b) = fy (originLocalizedU a b))
    (hy : fz (localizedY a b) * fy (originLocalizedV a b) = 1) :
    fz (outputX a b) * fy (originOutputV a b) = fy (originOutputU a b) ∧
      fz (outputY a b) * fy (originOutputV a b) = 1 := by
  have h := overlap_output_coordinates
    (fy (originLocalizedBase a b a)) (fy (originLocalizedBase a b b))
    (fz (localizedX a b)) (fz (localizedY a b))
    (fy (originLocalizedU a b)) (fy (originLocalizedV a b))
    (fz (localizedInvX a b)) (fy (originInvH a b)) hx hy (mapped_origin_source_equation a b fy)
    (mapped_affine_inverse a b fz) (mapped_origin_inverse a b fy)
  constructor
  · rw [map_outputX a b fz, map_originOutputV a b fy, map_originOutputU a b fy, hb a, hb b]
    exact (mul_comm _ _).trans h.1
  · rw [map_outputY a b fz, map_originOutputV a b fy, hb a, hb b]
    exact (mul_comm _ _).trans h.2

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.localizedOverlap_output_coordinates
