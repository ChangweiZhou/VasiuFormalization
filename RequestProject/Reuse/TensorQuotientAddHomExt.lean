import Mathlib.LinearAlgebra.TensorProduct.Quotient
noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uX uP uZ
variable (R : Type uR) [CommRing R]
  (X : Type uX) [AddCommGroup X] [Module R X]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (Q : Submodule R P) (Z : Type uZ) [AddCommGroup Z]
theorem tensorQuotientAddHom_ext (f g : X ⊗[R] (P ⧸ Q) →+ Z)
    (h : ∀ (a : X) (u : P), f (a ⊗ₜ[R] (Submodule.Quotient.mk u : P ⧸ Q)) =
      g (a ⊗ₜ[R] (Submodule.Quotient.mk u : P ⧸ Q))) : ∀ v, f v = g v := by
  intro v
  induction v using TensorProduct.induction_on with
  | zero => exact f.map_zero.trans g.map_zero.symm
  | tmul a q =>
    induction q using Submodule.Quotient.induction_on with
    | _ u => exact h a u
  | add v w hv hw => exact (f.map_add v w).trans ((congrArg₂ (· + ·) hv hw).trans (g.map_add v w).symm)
end VasiuICM
set_option pp.universes true
#check @VasiuICM.tensorQuotientAddHom_ext
#print axioms VasiuICM.tensorQuotientAddHom_ext
