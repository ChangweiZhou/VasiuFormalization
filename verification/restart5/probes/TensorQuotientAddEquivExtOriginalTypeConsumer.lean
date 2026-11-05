import RequestProject.Reuse.TensorQuotientAddEquivExt
set_option pp.universes true
noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uX uP uG uZ
variable (R : Type uR) [CommRing R]
  (X : Type uX) [AddCommGroup X] [Module R X]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (Q : Submodule R P) (G : Type uG) [AddCommGroup G]
  (Z : Type uZ) [AddCommGroup Z]
theorem consume_tensorQuotientAddEquiv_ext (E : G ≃+ X ⊗[R] (P ⧸ Q))
    (gen : X → P → G)
    (hE : ∀ a u, E (gen a u) = a ⊗ₜ[R] (Submodule.Quotient.mk u : P ⧸ Q))
    (f g : G →+ Z) (h : ∀ a u, f (gen a u) = g (gen a u)) : ∀ z, f z = g z := tensorQuotientAddEquiv_ext R X P Q G Z E gen hE f g h
end VasiuICM
