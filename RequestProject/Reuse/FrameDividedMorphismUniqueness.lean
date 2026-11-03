import RequestProject.Reuse.FrameKernelSubmoduleCertificate

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (σ : A →+* A)
  (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

theorem frameDividedMorphism_unique (Q : Submodule A M) (Q' : Submodule A N)
    (D : Q →ₛₗ[σ] M) (D' : Q' →ₛₗ[σ] N)
    (hD : Submodule.span A (Set.range D) = ⊤)
    (K : Ideal A) (hK : idealModuleProduct A N K ≤ (LinearMap.ker D').map Q'.subtype)
    (f g : M →ₗ[A] N) (fq gq : Q →ₗ[A] Q')
    (hf : ∀ q : Q, (fq q : N) = f (q : M))
    (hg : ∀ q : Q, (gq q : N) = g (q : M))
    (hfc : ∀ q : Q, f (D q) = D' (fq q))
    (hgc : ∀ q : Q, g (D q) = D' (gq q))
    (hred : ∀ v : M, f v - g v ∈ idealModuleProduct A N K) : f = g := by
  apply LinearMap.ext_on (s := Set.range D) hD
  rintro _ ⟨q,rfl⟩
  rw [hfc,hgc]
  have hk := hK (hred (q : M))
  obtain ⟨z,hz,hzval⟩ := hk
  have he : z = fq q - gq q := by
    apply Subtype.ext
    change (z : N) = (fq q : N) - (gq q : N)
    rw [hf,hg]
    exact hzval
  have hz0 : D' z = 0 := hz
  rw [he,map_sub] at hz0
  exact sub_eq_zero.mp hz0

end VasiuICM
