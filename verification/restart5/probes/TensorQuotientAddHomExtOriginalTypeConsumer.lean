import RequestProject.Reuse.TensorQuotientAddHomExt
set_option pp.universes true
noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uX uP uZ
variable (R : Type uR) [CommRing R]
  (X : Type uX) [AddCommGroup X] [Module R X]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (Q : Submodule R P) (Z : Type uZ) [AddCommGroup Z]
theorem consume_tensorQuotientAddHom_ext (f g : X ⊗[R] (P ⧸ Q) →+ Z)
    (h : ∀ (a : X) (u : P), f (a ⊗ₜ[R] (Submodule.Quotient.mk u : P ⧸ Q)) =
      g (a ⊗ₜ[R] (Submodule.Quotient.mk u : P ⧸ Q))) : ∀ v, f v = g v := tensorQuotientAddHom_ext R X P Q Z f g h
end VasiuICM
