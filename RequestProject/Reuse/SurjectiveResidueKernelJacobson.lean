import RequestProject.Reuse.SurjectiveRingHomJacobson

noncomputable section
namespace VasiuICM
variable (A B k : Type*) [CommRing A] [CommRing B] [CommRing k]

theorem surjectiveResidueKernel_le_jacobson (f : A →+* B) (hf : Function.Surjective f)
    (ρ : A →+* k) (τ : B →+* k) (hcomm : ∀ a, τ (f a)=ρ a)
    (hρ : RingHom.ker ρ ≤ Ring.jacobson A) :
    RingHom.ker τ ≤ Ring.jacobson B := by
  intro b hb
  obtain ⟨a,rfl⟩ := hf b
  have ha : a ∈ RingHom.ker ρ := by
    change ρ a=0
    rw [← hcomm]
    exact hb
  exact surjectiveRingHom_map_mem_jacobson A B f hf a (hρ ha)
end VasiuICM
