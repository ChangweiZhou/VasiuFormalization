import RequestProject.Reuse.FrameKernelSubmoduleCertificate

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (σ : A →+* A)
  (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  (Q : Submodule A M) (Q' K : Submodule A N)

def submoduleKernelCorrection (δ : M →ₗ[A] N) (hδ : ∀ v, δ v ∈ K) (hKQ : K ≤ Q') : Q →ₗ[A] Q' :=
  (δ.codRestrict Q' (fun v => hKQ (hδ v))).comp Q.subtype

theorem submoduleKernelCorrection_coe (δ : M →ₗ[A] N) (hδ : ∀ v, δ v ∈ K) (hKQ : K ≤ Q') (q : Q) :
    (submoduleKernelCorrection A M N Q Q' K δ hδ hKQ q : N) = δ (q : M) := rfl

theorem submoduleKernelCorrection_divided (δ : M →ₗ[A] N) (hδ : ∀ v, δ v ∈ K) (hKQ : K ≤ Q')
    (D' : Q' →ₛₗ[σ] N) (hKD : K ≤ (LinearMap.ker D').map Q'.subtype) (q : Q) :
    D' (submoduleKernelCorrection A M N Q Q' K δ hδ hKQ q) = 0 := by
  obtain ⟨z,hz,hzv⟩ := hKD (hδ (q : M))
  have he : z = submoduleKernelCorrection A M N Q Q' K δ hδ hKQ q := by
    apply Subtype.ext
    exact hzv
  rw [← he]
  exact hz

theorem submoduleKernelCorrection_frobenius (δ : M →ₗ[A] N) (hδ : ∀ v, δ v ∈ K)
    (F' : N →ₛₗ[σ] N) (hKF : K ≤ LinearMap.ker F') (v : M) : F' (δ v) = 0 :=
  hKF (hδ v)

theorem submoduleKernelCorrection_add_coe (δ : M →ₗ[A] N) (hδ : ∀ v, δ v ∈ K) (hKQ : K ≤ Q')
    (f : M →ₗ[A] N) (fq : Q →ₗ[A] Q') (hf : ∀ q : Q, (fq q : N) = f (q : M)) (q : Q) :
    ((fq + submoduleKernelCorrection A M N Q Q' K δ hδ hKQ) q : N) = (f+δ) (q : M) := by
  change (fq q : N) + δ (q : M) = f (q : M) + δ (q : M)
  rw [hf]

end VasiuICM
