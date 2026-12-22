import RequestProject.Vasiu.AugmentedCechCoefficientExtension
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Span.Basic

noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R D Q Z Qt Zt : Type u} [CommRing R] [CommRing D] [Algebra R D]
  [AddCommGroup Q] [Module R Q] [AddCommGroup Z] [Module R Z]
  [AddCommGroup Qt] [Module D Qt] [AddCommGroup Zt] [Module D Zt]

/-- Literal quotient-differential rTensor injectivity from the ACTUAL target
kernel line and original tensor square. Not even D being a field is needed. -/
theorem boundaryQuotient_rTensor_injective
    (c : Q) (ct : Qt) (ψ : Q →ₗ[R] Z) (ψt : Qt →ₗ[D] Zt)
    (E : D ⊗[R] Q ≃ₗ[D] Qt) (F : D ⊗[R] Z ≃ₗ[D] Zt)
    (hE : ∀ d : D, E (d ⊗ₜ[R] c) = d • ct)
    (hsquare : ∀ y : D ⊗[R] Q, F (ψ.baseChange D y) = ψt (E y))
    (hker : ∀ y : Qt, ψt y = 0 → ∃ d : D, y = d • ct)
    (β : (Q ⧸ LinearMap.range (LinearMap.toSpanSingleton R Q c)) →ₗ[R] Z)
    (hβ : β.comp (LinearMap.range (LinearMap.toSpanSingleton R Q c)).mkQ = ψ) :
    Function.Injective (β.rTensor D) := by
  let α := LinearMap.toSpanSingleton R Q c
  let π : Q →ₗ[R] Q ⧸ LinearMap.range α := (LinearMap.range α).mkQ
  have hπ : Function.Surjective π := Submodule.mkQ_surjective _
  have hqc : π c = 0 := by
    apply (LinearMap.exact_map_mkQ_range α c).mpr
    exact ⟨1,by simp only [α,LinearMap.toSpanSingleton_apply,one_smul]⟩
  have hswap (y : Q ⊗[R] D) :
      ψ.baseChange D ((TensorProduct.comm R Q D) y) =
        (TensorProduct.comm R Z D) (ψ.rTensor D y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul q d => simp
    | add x y hx hy => simp [hx,hy]
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,hy⟩ := LinearMap.rTensor_surjective D hπ x
  have hψy : ψ.rTensor D y = 0 := by
    rw [← hβ,LinearMap.rTensor_comp,LinearMap.comp_apply,hy]
    exact hx
  have htarget : ψt (E ((TensorProduct.comm R Q D) y)) = 0 := by
    rw [← hsquare,hswap,hψy,map_zero,map_zero]
  obtain ⟨d,hd⟩ := hker _ htarget
  have hEy : (TensorProduct.comm R Q D) y = d ⊗ₜ[R] c :=
    E.injective (hd.trans (hE d).symm)
  have hyform : y = c ⊗ₜ[R] d := by
    apply (TensorProduct.comm R Q D).injective
    simpa only [TensorProduct.comm_tmul] using! hEy
  rw [hyform,LinearMap.rTensor_tmul,hqc,TensorProduct.zero_tmul] at hy
  exact hy.symm

end VasiuICM

#print axioms VasiuICM.boundaryQuotient_rTensor_injective
