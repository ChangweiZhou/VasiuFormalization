import RequestProject.Reuse.SemilinearSupCompatibleExtension

noncomputable section
namespace VasiuICM
variable (A B N : Type*) [CommRing A] [CommRing B] [AddCommGroup N]
  (σ : A →+* A) (H K : Submodule A A)

theorem semilinearSupCompatibleExtension_naturality
    (F : H →ₛₗ[σ] A) (G : K →ₛₗ[σ] A)
    (hFG : ∀ (h : H) (k : K), (h:A)=(k:A) → F h=G k)
    (f : A →+* B) (j : ↥(H ⊔ K) →+ N) (D : N →+ B)
    (hF : ∀ h : H, f (F h) = D (j (submoduleSupAddition A A H K (h,0))))
    (hG : ∀ k : K, f (G k) = D (j (submoduleSupAddition A A H K (0,k))))
    (x : ↥(H ⊔ K)) :
    f (semilinearSupCompatibleExtension A A A σ H K F G hFG x) = D (j x) := by
  obtain ⟨⟨h,k⟩,rfl⟩ := submoduleSupAddition_surjective A A H K x
  have hs : submoduleSupAddition A A H K (h,k) =
      submoduleSupAddition A A H K (h,0) + submoduleSupAddition A A H K (0,k) := by
    apply Subtype.ext
    change (h:A)+(k:A) = ((h:A)+0)+(0+(k:A))
    simp only [add_zero,zero_add]
  rw [semilinearSupCompatibleExtension_add,map_add,hF,hG,hs,map_add,map_add]
end VasiuICM
