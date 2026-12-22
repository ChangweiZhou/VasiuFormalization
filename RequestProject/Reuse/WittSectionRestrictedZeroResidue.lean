import RequestProject.Reuse.WittSectionRestrictedSubring

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A k : Type*) [CommRing A] [CommRing k]

theorem wittSectionRestricted_restricted_of_residue_zero (ρ : A →+* k)
    (s : WittVector p k →+* WittVector p A)
    (hs : (WittVector.map ρ).comp s = RingHom.id (WittVector p k))
    (w : WittVector p A) (hw : w ∈ wittSectionRestrictedSubring p A k ρ s)
    (hzero : WittVector.map ρ w = 0) :
    wittIdealRestricted p A (RingHom.ker ρ) w := by
  obtain ⟨a,ha⟩ := hw
  have he := wittSectionRestricted_witness p A k ρ s hs w a ha
  have ha0 : a = 0 := he.symm.trans hzero
  simpa only [ha0,map_zero,sub_zero] using! ha

theorem wittSectionRestricted_mem_of_restricted (ρ : A →+* k)
    (s : WittVector p k →+* WittVector p A)
    (w : WittVector p A) (hw : wittIdealRestricted p A (RingHom.ker ρ) w) :
    w ∈ wittSectionRestrictedSubring p A k ρ s := by
  refine ⟨0, ?_⟩
  simpa only [map_zero,sub_zero] using! hw
end VasiuICM
