import RequestProject.Reuse.FrobeniusLinearizationBasis

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (σ : A →+* A)
  (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  {ι : Type*} [Finite ι] (b : Module.Basis ι A M)
  (Ψ : M →ₛₗ[σ] M) (hΨ : Submodule.span A (Set.range Ψ) = ⊤) (η : M →ₛₗ[σ] N)

def semilinearLinearizationCorrection : M →ₗ[A] N := by
  letI := ringHomTensorAddCommGroup A A σ M
  letI := ringHomTensorTargetModule A A σ M
  exact (ringHomTensorLinearization A A σ M N η).comp
    (ringHomTensorLinearizationEquiv A σ M b Ψ hΨ).symm.toLinearMap

theorem semilinearLinearizationCorrection_apply (v : M) :
    semilinearLinearizationCorrection A σ M N b Ψ hΨ η (Ψ v) = η v := by
  letI := ringHomTensorAddCommGroup A A σ M
  letI := ringHomTensorTargetModule A A σ M
  have h := ringHomTensorLinearizationEquiv_tmul A σ M b Ψ hΨ 1 v
  rw [one_smul] at h
  change ringHomTensorLinearization A A σ M N η
    ((ringHomTensorLinearizationEquiv A σ M b Ψ hΨ).symm (Ψ v)) = η v
  rw [← h,LinearEquiv.symm_apply_apply,ringHomTensorLinearization_tmul,one_smul]

theorem semilinearLinearizationCorrection_range (K : Submodule A N) (hη : ∀ v, η v ∈ K) :
    LinearMap.range (semilinearLinearizationCorrection A σ M N b Ψ hΨ η) ≤ K := by
  letI := ringHomTensorAddCommGroup A A σ M
  letI := ringHomTensorTargetModule A A σ M
  have hs : Submodule.span A (Set.range η) ≤ K := Submodule.span_le.mpr (by rintro _ ⟨v,rfl⟩; exact hη v)
  rintro _ ⟨v,rfl⟩
  apply hs
  rw [← ringHomTensorLinearization_range A A σ M N η]
  exact ⟨(ringHomTensorLinearizationEquiv A σ M b Ψ hΨ).symm v,rfl⟩

theorem semilinearLinearizationCorrection_unique (d : M →ₗ[A] N) (hd : ∀ v, d (Ψ v) = η v) :
    d = semilinearLinearizationCorrection A σ M N b Ψ hΨ η := by
  apply LinearMap.ext_on hΨ
  rintro _ ⟨v,rfl⟩
  rw [hd,semilinearLinearizationCorrection_apply]

end VasiuICM
