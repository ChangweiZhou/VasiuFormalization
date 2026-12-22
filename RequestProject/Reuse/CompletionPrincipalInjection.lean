import RequestProject.Reuse.CompletionPrincipalLocalData
import RequestProject.Reuse.PrincipalLocalCharZeroInjection

noncomputable section
namespace VasiuICM
open IsLocalRing
variable (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A] [CharZero B]
variable (p : ℕ) (hp : p ≠ 0) (hm : maximalIdeal A = Ideal.span {(p : A)})

include hp hm in
theorem completionPrincipal_natCastMap_injective
    (f : AdicCompletion (maximalIdeal A) A →+* B) : Function.Injective f := by
  letI := completionPrincipalLocalRing A (p : A) hm
  letI := completionPrincipal_hausdorff A (p : A) hm
  have hmax : maximalIdeal (AdicCompletion (maximalIdeal A) A) =
      Ideal.span {(p : AdicCompletion (maximalIdeal A) A)} := by
    simpa only [map_natCast] using! completionPrincipal_maximalIdeal A (p : A) hm
  exact principalLocal_charZeroMap_injective _ B p hp hmax f
end VasiuICM
#print axioms VasiuICM.completionPrincipal_natCastMap_injective
