import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section
open scoped TensorProduct
namespace VasiuICM

/-- A ring square can be checked on full pure tensors, with no inverse
computation in the eventual geometric application. -/
theorem tensorRingRestriction_receiver
    {R A B C D F : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] [CommRing F] [Algebra R A] [Algebra R B]
    (E : C ≃+* D) (T : A ⊗[R] B ≃+* D)
    (f : D →+* F) (g : C →+* F) (v : A → B → C)
    (hv : ∀ r b, E (v r b) = T (r ⊗ₜ[R] b))
    (hf : ∀ r b, f (T (r ⊗ₜ[R] b)) = g (v r b)) :
    ∀ s, f (E s) = g s := by
  let L := f.comp T.toRingHom
  let Q := g.comp (E.symm.toRingHom.comp T.toRingHom)
  have htmul (r : A) (b : B) : L (r ⊗ₜ[R] b) = Q (r ⊗ₜ[R] b) := by
    change f (T (r ⊗ₜ[R] b)) = g (E.symm (T (r ⊗ₜ[R] b)))
    rw [← hv, E.symm_apply_apply]
    exact (congrArg f (hv r b)).trans (hf r b)
  have h : L = Q := by
    apply Algebra.TensorProduct.ringHom_ext
    · ext r
      exact htmul r 1
    · ext b
      exact htmul 1 b
  intro s
  obtain ⟨x,hx⟩ := T.surjective (E s)
  have hh := DFunLike.congr_fun h x
  change f (T x) = g (E.symm (T x)) at hh
  rw [hx,E.symm_apply_apply] at hh
  exact hh

end VasiuICM
#print axioms VasiuICM.tensorRingRestriction_receiver
