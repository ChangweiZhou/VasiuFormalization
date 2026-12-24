import RequestProject.Reuse.SemilinearSupZeroExtension

noncomputable section
namespace VasiuICM
variable (R M N : Type*) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (σ : R →+* R) (H K : Submodule R M)

def semilinearSupCompatiblePair (F : H →ₛₗ[σ] N) (G : K →ₛₗ[σ] N) :
    (H × K) →ₛₗ[σ] N :=
  F.comp (LinearMap.fst R H K) + G.comp (LinearMap.snd R H K)

theorem semilinearSupCompatiblePair_kernel (F : H →ₛₗ[σ] N) (G : K →ₛₗ[σ] N)
    (hFG : ∀ (h : H) (k : K), (h:M)=(k:M) → F h=G k) :
    LinearMap.ker (submoduleSupAddition R M H K) ≤
      LinearMap.ker (semilinearSupCompatiblePair R M N σ H K F G) := by
  rintro ⟨h,k⟩ hz
  change F h + G k = 0
  have he : (h:M)+(k:M)=0 := congrArg Subtype.val hz
  have hh : (h:M)=((-k:K):M) := eq_neg_of_add_eq_zero_left he
  rw [hFG h (-k) hh,map_neg,neg_add_cancel]

def semilinearSupCompatibleExtension (F : H →ₛₗ[σ] N) (G : K →ₛₗ[σ] N)
    (hFG : ∀ (h : H) (k : K), (h:M)=(k:M) → F h=G k) :
    ↥(H ⊔ K) →ₛₗ[σ] N :=
  ((LinearMap.ker (submoduleSupAddition R M H K)).liftQ
    (semilinearSupCompatiblePair R M N σ H K F G)
    (semilinearSupCompatiblePair_kernel R M N σ H K F G hFG)).comp
    (LinearMap.quotKerEquivOfSurjective (submoduleSupAddition R M H K)
      (submoduleSupAddition_surjective R M H K)).symm.toLinearMap

theorem semilinearSupCompatibleExtension_add (F : H →ₛₗ[σ] N) (G : K →ₛₗ[σ] N)
    (hFG : ∀ (h : H) (k : K), (h:M)=(k:M) → F h=G k) (h : H) (k : K) :
    semilinearSupCompatibleExtension R M N σ H K F G hFG
      (submoduleSupAddition R M H K (h,k)) = F h+G k := by
  dsimp only [semilinearSupCompatibleExtension,LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [← LinearMap.quotKerEquivOfSurjective_apply_mk (submoduleSupAddition R M H K)
    (submoduleSupAddition_surjective R M H K) (h,k)]
  erw [LinearEquiv.symm_apply_apply]
  rfl
end VasiuICM
