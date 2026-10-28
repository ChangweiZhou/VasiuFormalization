import Mathlib.RingTheory.TensorProduct.Basic

/-! A bounded canonical composition receiver for tensor ring comparisons.
All identities are the supplied pure-tensor identities of the actual maps. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R A B C D : Type u} [CommRing R] [CommRing A] [CommRing B]
variable [CommRing C] [CommRing D] [Algebra R A] [Algebra R B]

theorem tensorRingComparison_receiver
    (E : A ⊗[R] B ≃+* C) (F : A ⊗[R] B ≃+* D)
    (l : A →+* C) (r : B →+* C) (k : B → D)
    (hE : ∀ a b, E (a ⊗ₜ[R] b) = l a * r b)
    (hF : ∀ b, F (1 ⊗ₜ[R] b) = k b) :
    ∃ G : C ≃+* D,
      (∀ a b, G (l a * r b) = F (a ⊗ₜ[R] b)) ∧
      ∀ b, G (r b) = k b := by
  refine ⟨E.symm.trans F, ?_, ?_⟩
  · intro a b
    change F (E.symm (l a * r b)) = F (a ⊗ₜ[R] b)
    exact congrArg F ((congrArg E.symm (hE a b)).symm.trans
      (E.symm_apply_apply (a ⊗ₜ[R] b)))
  · intro b
    have hb : E (1 ⊗ₜ[R] b) = r b := by
      rw [hE,map_one,one_mul]
    change F (E.symm (r b)) = k b
    exact (congrArg F ((congrArg E.symm hb).symm.trans
      (E.symm_apply_apply (1 ⊗ₜ[R] b)))).trans (hF b)

end VasiuICM
#print axioms VasiuICM.tensorRingComparison_receiver
