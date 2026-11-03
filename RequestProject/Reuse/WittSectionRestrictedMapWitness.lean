import RequestProject.Reuse.WittRestrictedIdealMap
import RequestProject.Reuse.WittSectionRestrictedSubring

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A B k : Type*) [CommRing A] [CommRing B] [CommRing k]

theorem wittSectionRestricted_map_witness (f : A →+* B) (J : Ideal A)
    (ρ : A →+* k) (hρ : RingHom.ker ρ = J) (s : WittVector p k →+* WittVector p A)
    (w : WittVector p A) (hw : w ∈ wittSectionRestrictedSubring p A k ρ s) :
    ∃ a : WittVector p k, WittVector.map f w - WittVector.map f (s a) ∈
      wittRestrictedIdeal p B (Ideal.map f J) := by
  obtain ⟨a,ha⟩ := hw
  refine ⟨a,?_⟩
  rw [← map_sub]
  change w-s a ∈ wittRestrictedIdeal p A (RingHom.ker ρ) at ha
  rw [hρ] at ha
  exact wittRestrictedIdeal_map p A B f J (Ideal.map f J) le_rfl _ ha
end VasiuICM
