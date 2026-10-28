import Mathlib.RingTheory.Idempotents
noncomputable section
universe u
namespace VasiuICM

theorem idempotent_unique_lift_of_ringEquiv
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (E : A ≃+* B) (f : B →+* C) (c : C)
    (h : ∃! b : B, IsIdempotentElem b ∧ f b = c) :
    ∃! a : A, IsIdempotentElem a ∧ f (E a) = c := by
  obtain ⟨b,hb,hu⟩ := h
  refine ⟨E.symm b,⟨hb.1.map E.symm.toRingHom,?_⟩,?_⟩
  · rw [E.apply_symm_apply]; exact hb.2
  · intro a ha
    apply E.injective
    rw [E.apply_symm_apply]
    exact hu (E a) ⟨ha.1.map E.toRingHom,ha.2⟩

end VasiuICM
#print axioms VasiuICM.idempotent_unique_lift_of_ringEquiv
