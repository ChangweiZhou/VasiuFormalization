import RequestProject.Reuse.IdealNormalGivenOperatorsRecovery
import Mathlib.RingTheory.Ideal.Operations

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (σ : A →+* A)
  (M : Type*) [AddCommGroup M] [Module A M]

theorem semilinear_ideal_smul_le_ker (K : Ideal A) (hK : ∀ a ∈ K, σ a = 0)
    (F : M →ₛₗ[σ] M) : K • (⊤ : Submodule A M) ≤ LinearMap.ker F := by
  apply Submodule.smul_le.mpr
  intro a ha v hv
  change F (a • v) = 0
  rw [F.map_smulₛₗ,hK a ha,zero_smul]

theorem divided_ideal_smul_le_kernel_image (I K : Ideal A) (hKI : K ≤ I)
    (F1 : I →ₛₗ[σ] A) (hK : ∀ a : I, (a : A) ∈ K → F1 a = 0)
    (Q : Submodule A M) (hIQ : ∀ (a : I) (v : M), (a : A) • v ∈ Q)
    (D : Q →ₛₗ[σ] M) (F : M →ₛₗ[σ] M)
    (hact : ∀ (a : I) (v : M), D ⟨(a : A) • v,hIQ a v⟩ = F1 a • F v) :
    K • (⊤ : Submodule A M) ≤ (LinearMap.ker D).map Q.subtype := by
  apply Submodule.smul_le.mpr
  intro a ha v hv
  let ai : I := ⟨a,hKI ha⟩
  refine ⟨⟨a • v,hIQ ai v⟩,?_,rfl⟩
  change D ⟨a • v,hIQ ai v⟩ = 0
  rw [hact ai v,hK ai ha,zero_smul]

end VasiuICM
