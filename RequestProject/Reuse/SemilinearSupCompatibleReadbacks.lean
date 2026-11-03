import RequestProject.Reuse.SemilinearSupCompatibleExtension

noncomputable section
namespace VasiuICM
variable (R M N : Type*) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (σ : R →+* R) (H K : Submodule R M)
variable (F : H →ₛₗ[σ] N) (G : K →ₛₗ[σ] N)
  (hFG : ∀ (h : H) (k : K), (h:M)=(k:M) → F h=G k)

theorem semilinearSupCompatibleExtension_left (h : H) :
    semilinearSupCompatibleExtension R M N σ H K F G hFG
      (submoduleSupAddition R M H K (h,0)) = F h := by
  rw [semilinearSupCompatibleExtension_add,map_zero,add_zero]

theorem semilinearSupCompatibleExtension_right (k : K) :
    semilinearSupCompatibleExtension R M N σ H K F G hFG
      (submoduleSupAddition R M H K (0,k)) = G k := by
  rw [semilinearSupCompatibleExtension_add,map_zero,zero_add]
end VasiuICM
