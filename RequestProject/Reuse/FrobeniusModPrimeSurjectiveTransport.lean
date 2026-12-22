import Mathlib.RingTheory.Ideal.Maps

namespace VasiuICM
variable (p : ℕ) (A B : Type*) [CommRing A] [CommRing B]

theorem frobeniusModPrime_surjective_transport (σ : A →+* A) (τ : B →+* B)
    (f : A →+* B) (hf : Function.Surjective f) (hcomm : ∀ a, f (σ a) = τ (f a))
    (hmod : ∀ a, σ a-a^p ∈ Ideal.span {(p:A)}) :
    ∀ b, τ b-b^p ∈ Ideal.span {(p:B)} := by
  intro b
  obtain ⟨a,rfl⟩ := hf b
  have h := Ideal.mem_map_of_mem f (hmod a)
  rw [Ideal.map_span,Set.image_singleton,map_natCast] at h
  simpa only [map_sub,map_pow,hcomm] using! h
end VasiuICM
