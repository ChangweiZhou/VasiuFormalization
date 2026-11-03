import RequestProject.Reuse.RingHomScalarExtensionData

noncomputable section
namespace VasiuICM
open TensorProduct
variable (R S : Type*) [CommRing R] [CommRing S] (f : R →+* S)
  (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

theorem ringHomTensor_span_of_surjective (Ψ : M →ₛₗ[f] N) :
    letI := ringHomTensorAddCommGroup R S f M
    letI := ringHomTensorTargetModule R S f M
    ∀ ℓ : ringHomTensorCarrier R S f M →ₗ[S] N,
      (∀ s m, ℓ (ringHomTensorTmul R S f M s m) = s • Ψ m) →
      Function.Surjective ℓ → Submodule.span S (Set.range Ψ) = ⊤ := by
  letI := ringHomTensorAddCommGroup R S f M
  letI := ringHomTensorTargetModule R S f M
  intro ℓ hℓ hsurj
  apply top_unique
  intro n hn
  clear hn
  obtain ⟨z, rfl⟩ := hsurj n
  letI := f.toAlgebra
  change ℓ z ∈ Submodule.span S (Set.range Ψ)
  induction z using TensorProduct.induction_on with
  | zero => exact (map_zero ℓ).symm ▸ (Submodule.zero_mem _)
  | tmul s m =>
    rw [show ℓ (s ⊗ₜ[R] m) = s • Ψ m from hℓ s m]
    exact Submodule.smul_mem _ s (Submodule.subset_span ⟨m, rfl⟩)
  | add z w hz hw =>
    rw [map_add]
    exact Submodule.add_mem _ hz hw

theorem ringHomTensor_span_of_equiv (Ψ : M →ₛₗ[f] N) :
    letI := ringHomTensorAddCommGroup R S f M
    letI := ringHomTensorTargetModule R S f M
    ∀ e : ringHomTensorCarrier R S f M ≃ₗ[S] N,
      (∀ s m, e (ringHomTensorTmul R S f M s m) = s • Ψ m) →
      Submodule.span S (Set.range Ψ) = ⊤ := by
  letI := ringHomTensorAddCommGroup R S f M
  letI := ringHomTensorTargetModule R S f M
  intro e he
  exact ringHomTensor_span_of_surjective R S f M N Ψ e.toLinearMap he e.surjective

end VasiuICM
