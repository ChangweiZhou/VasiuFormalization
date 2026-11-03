import Mathlib.RingTheory.Jacobson.Ideal

namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B]

theorem surjectiveRingHom_map_mem_jacobson (f : A →+* B) (hf : Function.Surjective f)
    (x : A) (hx : x ∈ Ring.jacobson A) : f x ∈ Ring.jacobson B := by
  change x ∈ Ideal.comap f (Ring.jacobson B)
  rw [← Ideal.jacobson_bot, Ideal.comap_jacobson_of_surjective hf]
  exact Ideal.ringJacobson_le_jacobson hx
end VasiuICM
