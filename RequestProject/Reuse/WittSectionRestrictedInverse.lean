import RequestProject.Reuse.WittSectionRestrictedSubring

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A k : Type*) [CommRing A] [CommRing k]

theorem wittSectionRestrictedSubring_inverse_mem
    (ρ : A →+* k) (s : WittVector p k →+* WittVector p A)
    (hsplit : (WittVector.map ρ).comp s = RingHom.id (WittVector p k))
    (w v : WittVector p A) (hw : w ∈ wittSectionRestrictedSubring p A k ρ s)
    (hv : w*v=1) : v ∈ wittSectionRestrictedSubring p A k ρ s := by
  obtain ⟨a,ha⟩ := hw
  have hae := wittSectionRestricted_witness p A k ρ s hsplit w a ha
  let b := WittVector.map ρ v
  have hab : a*b=1 := by
    rw [← hae]
    change WittVector.map ρ w * WittVector.map ρ v = 1
    rw [← map_mul, hv, map_one]
  have hsab : s a * s b = 1 := by rw [← map_mul, hab, map_one]
  refine ⟨b, ?_⟩
  have he : v-s b = -((w-s a)*(v*s b)) := by
    calc v-s b = v*(s a*s b)-(w*v)*s b := by rw [hsab,hv]; ring
         _ = -((w-s a)*(v*s b)) := by ring
  rw [he]
  exact wittIdealRestricted_neg p A (RingHom.ker ρ) _
    (wittIdealRestricted_mul p A (RingHom.ker ρ) _ _ ha)

theorem wittSectionRestrictedSubring_isUnit
    (ρ : A →+* k) (s : WittVector p k →+* WittVector p A)
    (hsplit : (WittVector.map ρ).comp s = RingHom.id (WittVector p k))
    (w : wittSectionRestrictedSubring p A k ρ s)
    (hu : IsUnit (w : WittVector p A)) : IsUnit w := by
  obtain ⟨u,hu⟩ := hu
  have hv : (w : WittVector p A) * (↑(u⁻¹) : WittVector p A) = 1 := by rw [← hu]; exact u.mul_inv
  have hm := wittSectionRestrictedSubring_inverse_mem p A k ρ s hsplit w _ w.property hv
  let v : wittSectionRestrictedSubring p A k ρ s := ⟨↑(u⁻¹),hm⟩
  have he : w*v=1 := by apply Subtype.ext; exact hv
  exact isUnit_iff_exists_inv.mpr ⟨v,he⟩

end VasiuICM
