import RequestProject.Reuse.WittSectionRestrictedMapWitness
import RequestProject.Reuse.WittRestrictedFiniteTailLift

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A B k : Type*) [CommRing A] [CommRing B] [CommRing k]

theorem wittSectionRestricted_lift_witness (f : A →+* B) (hf : Function.Surjective f)
    (J : Ideal A) (N : ℕ) (hJ : (Ideal.map f J)^N = ⊥)
    (ρ : A →+* k) (hρ : RingHom.ker ρ = J) (s : WittVector p k →+* WittVector p A)
    (w : WittVector p B)
    (hw : ∃ a : WittVector p k, w-WittVector.map f (s a) ∈ wittRestrictedIdeal p B (Ideal.map f J)) :
    ∃ u : WittVector p A, u ∈ wittSectionRestrictedSubring p A k ρ s ∧ WittVector.map f u = w := by
  obtain ⟨a,ha⟩ := hw
  have ht := wittRestrictedIdeal_nilpotent_finite_support p B (Ideal.map f J) N hJ _ ha
  obtain ⟨v,hv,he⟩ := wittRestrictedIdeal_lift_finite_tail p A B f hf J
    (w-WittVector.map f (s a)) ha.1 ht
  refine ⟨s a+v,?_,?_⟩
  · refine ⟨a,?_⟩
    rw [add_sub_cancel_left]
    change v ∈ wittRestrictedIdeal p A (RingHom.ker ρ)
    rw [hρ]
    exact hv
  · rw [map_add,he]
    abel
end VasiuICM
