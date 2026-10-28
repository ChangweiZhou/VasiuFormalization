import Mathlib.LinearAlgebra.TensorProduct.RightExactness

noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R P Q Z N : Type u} [CommRing R]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  [AddCommGroup Z] [Module R Z] [AddCommGroup N] [Module R N]

/-- Right exactness and injection of the actual descended quotient map
imply exactness after tensoring; no flatness hypothesis is needed. -/
theorem rTensor_exact_of_quotient_injective (α : P →ₗ[R] Q)
    (ψ : Q →ₗ[R] Z) (β : (Q ⧸ LinearMap.range α) →ₗ[R] Z)
    (hβ : β.comp (LinearMap.range α).mkQ = ψ)
    (hinj : Function.Injective (β.rTensor N)) :
    Function.Exact (α.rTensor N) (ψ.rTensor N) := by
  let π : Q →ₗ[R] Q ⧸ LinearMap.range α := (LinearMap.range α).mkQ
  have hex : Function.Exact (α.rTensor N) (π.rTensor N) :=
    _root_.rTensor_exact N (LinearMap.exact_map_mkQ_range α)
      (Submodule.mkQ_surjective _)
  have hcomp (x : Q ⊗[R] N) :
      β.rTensor N (π.rTensor N x) = ψ.rTensor N x := by
    rw [← LinearMap.comp_apply,← LinearMap.rTensor_comp,hβ]
  intro x
  constructor
  · intro hx
    apply (hex x).mp
    apply hinj
    rw [hcomp,hx,map_zero]
  · rintro ⟨y,rfl⟩
    rw [← hcomp]
    have hzero := (hex (α.rTensor N y)).mpr ⟨y,rfl⟩
    rw [hzero,map_zero]

end VasiuICM
#print axioms VasiuICM.rTensor_exact_of_quotient_injective
