import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Prod

noncomputable section
namespace VasiuICM
variable (R M N : Type*) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (σ : R →+* R) (H K : Submodule R M)

def submoduleSupAddition : (H × K) →ₗ[R] ↥(H ⊔ K) where
  toFun z := ⟨z.1.val + z.2.val, (H ⊔ K).add_mem ((show H ≤ H ⊔ K from le_sup_left) z.1.property) ((show K ≤ H ⊔ K from le_sup_right) z.2.property)⟩
  map_add' x y := by apply Subtype.ext; simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add]; exact add_add_add_comm _ _ _ _
  map_smul' r z := by apply Subtype.ext; exact (smul_add r z.1.val z.2.val).symm

theorem submoduleSupAddition_surjective : Function.Surjective (submoduleSupAddition R M H K) := by
  rintro ⟨z,hz⟩
  obtain ⟨h,hh,k,hk,rfl⟩ := Submodule.mem_sup.mp hz
  exact ⟨(⟨h,hh⟩,⟨k,hk⟩),rfl⟩

def semilinearSupPair (F : H →ₛₗ[σ] N) : (H × K) →ₛₗ[σ] N :=
  F.comp (LinearMap.fst R H K)

theorem semilinearSupPair_kernel (F : H →ₛₗ[σ] N)
    (hF : ∀ h : H, (h : M) ∈ K → F h = 0) :
    LinearMap.ker (submoduleSupAddition R M H K) ≤ LinearMap.ker (semilinearSupPair R M N σ H K F) := by
  rintro ⟨h,k⟩ hz
  change F h = 0
  apply hF
  have he : (h : M) + (k : M) = 0 := congrArg Subtype.val hz
  have hh : (h : M) = -(k : M) := eq_neg_of_add_eq_zero_left he
  rw [hh]
  exact K.neg_mem k.property

def semilinearSupZeroExtension (F : H →ₛₗ[σ] N)
    (hF : ∀ h : H, (h : M) ∈ K → F h = 0) : ↥(H ⊔ K) →ₛₗ[σ] N :=
  ((LinearMap.ker (submoduleSupAddition R M H K)).liftQ
    (semilinearSupPair R M N σ H K F) (semilinearSupPair_kernel R M N σ H K F hF)).comp
    (LinearMap.quotKerEquivOfSurjective (submoduleSupAddition R M H K)
      (submoduleSupAddition_surjective R M H K)).symm.toLinearMap

theorem semilinearSupZeroExtension_add (F : H →ₛₗ[σ] N)
    (hF : ∀ h : H, (h : M) ∈ K → F h = 0) (h : H) (k : K) :
    semilinearSupZeroExtension R M N σ H K F hF (submoduleSupAddition R M H K (h,k)) = F h := by
  dsimp only [semilinearSupZeroExtension,LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [← LinearMap.quotKerEquivOfSurjective_apply_mk (submoduleSupAddition R M H K)
    (submoduleSupAddition_surjective R M H K) (h,k)]
  erw [LinearEquiv.symm_apply_apply]
  rfl

end VasiuICM
