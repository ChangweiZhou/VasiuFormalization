import RequestProject.Reuse.ScalarExtensionGeneration

noncomputable section
namespace VasiuICM
open TensorProduct
variable (R S : Type*) [CommRing R] [CommRing S] (f : R →+* S)
  (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

def ringHomTensorSemilinear :
    letI := ringHomTensorAddCommGroup R S f M
    letI := ringHomTensorTargetModule R S f M
    (ringHomTensorCarrier R S f M →ₗ[S] N) → (M →ₛₗ[f] N) := by
  letI := ringHomTensorAddCommGroup R S f M
  letI := ringHomTensorTargetModule R S f M
  intro ℓ
  refine { toFun := fun m => ℓ (ringHomTensorTmul R S f M 1 m), map_add' := ?_, map_smul' := ?_ }
  · intro m n
    letI := f.toAlgebra
    change ℓ ((1:S) ⊗ₜ[R] (m+n)) = ℓ ((1:S) ⊗ₜ[R] m) + ℓ ((1:S) ⊗ₜ[R] n)
    rw [tmul_add, map_add]
  · intro r m
    have hb := ringHomTensor_balance R S f M r 1 m
    have hs := ringHomTensorTarget_smul R S f M (f r) 1 m
    rw [mul_one] at hb hs
    change ℓ (ringHomTensorTmul R S f M 1 (r • m)) =
      f r • ℓ (ringHomTensorTmul R S f M 1 m)
    rw [← hb, ← hs]
    exact ℓ.map_smul (f r) (ringHomTensorTmul R S f M 1 m)

theorem ringHomTensorSemilinear_tmul :
    letI := ringHomTensorAddCommGroup R S f M
    letI := ringHomTensorTargetModule R S f M
    ∀ (ℓ : ringHomTensorCarrier R S f M →ₗ[S] N) (s : S) (m : M),
      ℓ (ringHomTensorTmul R S f M s m) =
        s • ringHomTensorSemilinear R S f M N ℓ m := by
  letI := ringHomTensorAddCommGroup R S f M
  letI := ringHomTensorTargetModule R S f M
  intro ℓ s m
  have hs := ringHomTensorTarget_smul R S f M s 1 m
  rw [mul_one] at hs
  change ℓ (ringHomTensorTmul R S f M s m) = s • ℓ (ringHomTensorTmul R S f M 1 m)
  rw [← hs]
  exact ℓ.map_smul s (ringHomTensorTmul R S f M 1 m)

theorem ringHomTensorSemilinear_span :
    letI := ringHomTensorAddCommGroup R S f M
    letI := ringHomTensorTargetModule R S f M
    ∀ (e : ringHomTensorCarrier R S f M ≃ₗ[S] N),
      Submodule.span S (Set.range (ringHomTensorSemilinear R S f M N e.toLinearMap)) = ⊤ := by
  letI := ringHomTensorAddCommGroup R S f M
  letI := ringHomTensorTargetModule R S f M
  intro e
  exact ringHomTensor_span_of_equiv R S f M N _ e
    (ringHomTensorSemilinear_tmul R S f M N e.toLinearMap)

end VasiuICM
