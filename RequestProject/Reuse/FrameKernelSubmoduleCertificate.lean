import RequestProject.Reuse.FrameKernelOperatorVanishing

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M] [Module A M]

def idealModuleProduct (K : Ideal A) : Submodule A M := K • (⊤ : Submodule A M)

theorem idealModuleProduct_eq (K : Ideal A) : idealModuleProduct A M K = K • (⊤ : Submodule A M) := rfl

theorem idealModuleProduct_frobenius_kernel (σ : A →+* A) (K : Ideal A)
    (hK : ∀ a ∈ K, σ a = 0) (F : M →ₛₗ[σ] M) :
    idealModuleProduct A M K ≤ LinearMap.ker F :=
  semilinear_ideal_smul_le_ker A σ M K hK F

theorem idealModuleProduct_divided_kernel (σ : A →+* A) (I K : Ideal A) (hKI : K ≤ I)
    (F1 : I →ₛₗ[σ] A) (hK : ∀ a : I, (a : A) ∈ K → F1 a = 0)
    (Q : Submodule A M) (hIQ : ∀ (a : I) (v : M), (a : A) • v ∈ Q)
    (D : Q →ₛₗ[σ] M) (F : M →ₛₗ[σ] M)
    (hact : ∀ (a : I) (v : M), D ⟨(a : A) • v,hIQ a v⟩ = F1 a • F v) :
    idealModuleProduct A M K ≤ (LinearMap.ker D).map Q.subtype :=
  divided_ideal_smul_le_kernel_image A σ M I K hKI F1 hK Q hIQ D F hact

end VasiuICM
