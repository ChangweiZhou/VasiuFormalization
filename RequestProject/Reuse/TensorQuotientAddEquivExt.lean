import RequestProject.Reuse.TensorQuotientAddHomExt
noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uX uP uG uZ
variable (R : Type uR) [CommRing R]
  (X : Type uX) [AddCommGroup X] [Module R X]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (Q : Submodule R P) (G : Type uG) [AddCommGroup G]
  (Z : Type uZ) [AddCommGroup Z]
theorem tensorQuotientAddEquiv_ext (E : G ≃+ X ⊗[R] (P ⧸ Q))
    (gen : X → P → G)
    (hE : ∀ a u, E (gen a u) = a ⊗ₜ[R] (Submodule.Quotient.mk u : P ⧸ Q))
    (f g : G →+ Z) (h : ∀ a u, f (gen a u) = g (gen a u)) : ∀ z, f z = g z := by
  have hh := tensorQuotientAddHom_ext R X P Q Z
    (f.comp E.symm.toAddMonoidHom) (g.comp E.symm.toAddMonoidHom) (by
      intro a u
      change f (E.symm (a ⊗ₜ[R] (Submodule.Quotient.mk u : P ⧸ Q))) =
        g (E.symm (a ⊗ₜ[R] (Submodule.Quotient.mk u : P ⧸ Q)))
      rw [← hE a u, E.symm_apply_apply]
      exact h a u)
  intro z
  have hz := hh (E z)
  change f (E.symm (E z)) = g (E.symm (E z)) at hz
  simpa only [AddEquiv.symm_apply_apply] using! hz
end VasiuICM
set_option pp.universes true
#check @VasiuICM.tensorQuotientAddEquiv_ext
#print axioms VasiuICM.tensorQuotientAddEquiv_ext
