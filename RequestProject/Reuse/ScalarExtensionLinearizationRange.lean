import RequestProject.Reuse.ScalarExtensionLinearization

noncomputable section
namespace VasiuICM
open TensorProduct
variable (R S : Type*) [CommRing R] [CommRing S] (f : R →+* S)
  (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  (Ψ : M →ₛₗ[f] N)

theorem ringHomTensorLinearization_range :
    letI := ringHomTensorAddCommGroup R S f M
    letI := ringHomTensorTargetModule R S f M
    LinearMap.range (ringHomTensorLinearization R S f M N Ψ) =
      Submodule.span S (Set.range Ψ) := by
  letI := ringHomTensorAddCommGroup R S f M
  letI := ringHomTensorTargetModule R S f M
  apply le_antisymm
  · rintro n ⟨z,rfl⟩
    letI := f.toAlgebra
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul s m =>
      change s • Ψ m ∈ Submodule.span S (Set.range Ψ)
      exact Submodule.smul_mem _ s (Submodule.subset_span ⟨m,rfl⟩)
    | add z w hz hw => rw [map_add]; exact Submodule.add_mem _ hz hw
  · apply Submodule.span_le.mpr
    rintro n ⟨m,rfl⟩
    refine ⟨ringHomTensorTmul R S f M 1 m, ?_⟩
    rw [ringHomTensorLinearization_tmul, one_smul]

theorem ringHomTensorLinearization_surjective_iff :
    Function.Surjective (ringHomTensorLinearization R S f M N Ψ) ↔
      Submodule.span S (Set.range Ψ) = ⊤ := by
  letI := ringHomTensorAddCommGroup R S f M
  letI := ringHomTensorTargetModule R S f M
  rw [← LinearMap.range_eq_top, ringHomTensorLinearization_range]

theorem ringHomTensorSemilinear_linearization :
    ringHomTensorSemilinear R S f M N (ringHomTensorLinearization R S f M N Ψ) = Ψ := by
  ext m
  change (1:S) • Ψ m = Ψ m
  exact one_smul S (Ψ m)

theorem ringHomTensorLinearization_semilinear :
    letI := ringHomTensorAddCommGroup R S f M
    letI := ringHomTensorTargetModule R S f M
    ∀ ℓ : ringHomTensorCarrier R S f M →ₗ[S] N,
      ringHomTensorLinearization R S f M N (ringHomTensorSemilinear R S f M N ℓ) = ℓ := by
  letI := ringHomTensorAddCommGroup R S f M
  letI := ringHomTensorTargetModule R S f M
  intro ℓ
  apply LinearMap.ext
  intro z
  letI := f.toAlgebra
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul s m =>
    exact (ringHomTensorSemilinear_tmul R S f M N ℓ s m).symm
  | add z w hz hw => rw [map_add, map_add, hz, hw]

end VasiuICM
