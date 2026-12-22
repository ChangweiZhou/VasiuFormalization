import RequestProject.Reuse.CompletionPrincipalLocalData
import RequestProject.Reuse.PrincipalLocalNatPowersInjection

noncomputable section
namespace VasiuICM
open IsLocalRing
variable (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A]
variable (p : ℕ) (hm : maximalIdeal A = Ideal.span {(p : A)})

include hm in
theorem completionPrincipal_natPowersMap_injective
    (f : AdicCompletion (maximalIdeal A) A →+* B)
    (hnonzero : ∀ n : ℕ, (p : B) ^ n ≠ 0) : Function.Injective f := by
  letI := completionPrincipalLocalRing A (p : A) hm
  letI := completionPrincipal_hausdorff A (p : A) hm
  have hmax : maximalIdeal (AdicCompletion (maximalIdeal A) A) =
      Ideal.span {(p : AdicCompletion (maximalIdeal A) A)} := by
    simpa only [map_natCast] using! completionPrincipal_maximalIdeal A (p : A) hm
  exact principalLocal_natPowersMap_injective _ B p hmax f hnonzero
end VasiuICM
#print axioms VasiuICM.completionPrincipal_natPowersMap_injective
