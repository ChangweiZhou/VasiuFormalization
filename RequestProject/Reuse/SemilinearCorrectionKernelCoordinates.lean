import RequestProject.Reuse.SemilinearLinearizationCorrection
import RequestProject.Reuse.BasisIdealMultipleCoordinates

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (σ : A →+* A)
  (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (b : Module.Basis ι A M) (c : Module.Basis κ A N)
  (Ψ : M →ₛₗ[σ] M) (hΨ : Submodule.span A (Set.range Ψ) = ⊤)
  (η : M →ₛₗ[σ] N) (K : Ideal A)
  (hη : ∀ v : M, η v ∈ K • (⊤ : Submodule A N))

include hη in
theorem semilinearCorrection_basis_mem (j : ι) (i : κ) :
    c.repr (semilinearLinearizationCorrection A σ M N b Ψ hΨ η (b j)) i ∈ K := by
  have hr := semilinearLinearizationCorrection_range A σ M N b Ψ hΨ η
    (K • (⊤ : Submodule A N)) hη
  have hv := hr ⟨b j,rfl⟩
  exact (basis_mem_ideal_smul_top_iff A N κ c K _).mp hv i

/-- Produced kernel-valued coordinates of L(eta); no coordinate formula is assumed. -/
def semilinearCorrectionKernelCoordinates : ι × κ → K :=
  fun ji => ⟨c.repr (semilinearLinearizationCorrection A σ M N b Ψ hΨ η (b ji.1)) ji.2,
    semilinearCorrection_basis_mem A σ M N b c Ψ hΨ η K hη ji.1 ji.2⟩

theorem semilinearCorrectionKernelCoordinates_coe (j : ι) (i : κ) :
    (semilinearCorrectionKernelCoordinates A σ M N b c Ψ hΨ η K hη (j,i) : A) =
      c.repr (semilinearLinearizationCorrection A σ M N b Ψ hΨ η (b j)) i := rfl

end VasiuICM
