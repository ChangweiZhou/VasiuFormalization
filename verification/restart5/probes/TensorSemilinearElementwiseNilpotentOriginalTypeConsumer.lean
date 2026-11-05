import RequestProject.Reuse.TensorSemilinearElementwiseNilpotent

set_option pp.universes true
noncomputable section
namespace TensorSemilinearNilpotenceOriginalConsumer
open VasiuICM TensorProduct
universe uR uJ uP
variable (R : Type uR) [CommRing R] (σ : R →+* R)
  (J : Type uJ) [AddCommGroup J] [Module R J]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (δ : J →ₛₗ[σ] J) (F : P →ₛₗ[σ] P)

def consume_tensorSemilinearOperator : J ⊗[R] P →ₛₗ[σ] J ⊗[R] P :=
  VasiuICM.tensorSemilinearOperator R σ J P δ F

theorem consume_tensorSemilinearOperator_tmul (j : J) (x : P) :
    TensorProduct.map δ F (j ⊗ₜ[R] x) = δ j ⊗ₜ[R] F x :=
  VasiuICM.tensorSemilinearOperator_tmul R σ J P δ F j x

theorem consume_tensorSemilinearOperator_iterate_tmul (n : ℕ) (j : J) (x : P) :
    (TensorProduct.map δ F)^[n] (j ⊗ₜ[R] x) = δ^[n] j ⊗ₜ[R] F^[n] x :=
  VasiuICM.tensorSemilinearOperator_iterate_tmul R σ J P δ F n j x

theorem consume_tensorSemilinearOperator_elementwiseNilpotent
    (hδ : ∀ j : J, ∃ n : ℕ, δ^[n] j = 0) :
    ∀ z : J ⊗[R] P, ∃ n : ℕ, (TensorProduct.map δ F)^[n] z = 0 :=
  VasiuICM.tensorSemilinearOperator_elementwiseNilpotent R σ J P δ F hδ

theorem consume_tensorSemilinearOperator_correction_bijective
    (hδ : ∀ j : J, ∃ n : ℕ, δ^[n] j = 0) :
    Function.Bijective (additiveCorrection (J ⊗[R] P)
      (TensorProduct.map δ F).toAddMonoidHom) :=
  VasiuICM.tensorSemilinearOperator_correction_bijective R σ J P δ F hδ

end TensorSemilinearNilpotenceOriginalConsumer
