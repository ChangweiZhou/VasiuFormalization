import RequestProject.Reuse.SemilinearSupCompatibleExtension

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (σ : A →+* A) (H K : Submodule A A)

theorem semilinearSupCompatibleExtension_relation
    (F : H →ₛₗ[σ] A) (G : K →ₛₗ[σ] A)
    (hFG : ∀ (h : H) (k : K), (h:A)=(k:A) → F h=G k)
    (θ : A) (hF : ∀ h : H, σ (h:A)=θ*F h)
    (hG : ∀ k : K, σ (k:A)=θ*G k) (x : ↥(H ⊔ K)) :
    σ (x:A)=θ*semilinearSupCompatibleExtension A A A σ H K F G hFG x := by
  obtain ⟨⟨h,k⟩,rfl⟩ := submoduleSupAddition_surjective A A H K x
  rw [semilinearSupCompatibleExtension_add]
  change σ ((h:A)+(k:A))=θ*(F h+G k)
  rw [map_add,hF,hG,mul_add]
end VasiuICM
