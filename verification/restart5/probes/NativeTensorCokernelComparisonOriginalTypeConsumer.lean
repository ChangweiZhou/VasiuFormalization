import RequestProject.Reuse.NativeTensorCokernelComparison
noncomputable section
namespace VasiuICM

example :
    ∀ (R : Type*) (S : Type*) [CommRing R] [CommRing S] (f : R →+* S)
      (M : Type*) (N : Type*) [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N] (g : M →ₗ[R] N),
    letI := ringHomTensorAddCommGroup R S f M
    letI := ringHomTensorAddCommGroup R S f N
    letI := ringHomTensorAddCommGroup R S f (N ⧸ LinearMap.range g)
    letI := ringHomTensorTargetModule R S f M
    letI := ringHomTensorTargetModule R S f N
    letI := ringHomTensorTargetModule R S f (N ⧸ LinearMap.range g)
    ∃ C : (ringHomTensorCarrier R S f N ⧸ LinearMap.range (ringHomTensorMap R S f M N g)) ≃ₗ[S]
      ringHomTensorCarrier R S f (N ⧸ LinearMap.range g),
      (∀ z : ringHomTensorCarrier R S f N,
        C (Submodule.Quotient.mk z) =
          ringHomTensorMap R S f N (N ⧸ LinearMap.range g) (LinearMap.range g).mkQ z) ∧
      (∀ (s : S) (n : N),
        C (Submodule.Quotient.mk (ringHomTensorTmul R S f N s n)) =
          ringHomTensorTmul R S f (N ⧸ LinearMap.range g) s (Submodule.Quotient.mk n)) ∧
      (∀ (s : S) (n : N),
        C.symm (ringHomTensorTmul R S f (N ⧸ LinearMap.range g) s (Submodule.Quotient.mk n)) =
          Submodule.Quotient.mk (ringHomTensorTmul R S f N s n)) :=
  ringHomTensor_exists_cokernelComparison
end VasiuICM
