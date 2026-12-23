import RequestProject.Reuse.CompletionPrincipalInjection
import RequestProject.Reuse.PrincipalLocalCharZeroDomain
import RequestProject.Reuse.NYLLCompletion.NoetherianOfQuotient
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

noncomputable section
namespace VasiuICM
open IsLocalRing
variable (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A] [CharZero B]
variable (p : ℕ) (hp : p ≠ 0) (hm : maximalIdeal A = Ideal.span {(p : A)})
local notation "C" => AdicCompletion (maximalIdeal A) A

-- The given map is the actual already constructed extension in applications.
def completionPrincipalDomain (f : AdicCompletion (maximalIdeal A) A →+* B) : IsDomain C := by
  letI := completionPrincipalLocalRing A (p : A) hm
  letI := completionPrincipal_hausdorff A (p : A) hm
  letI := RingHom.charZero f
  have hmax : maximalIdeal C = Ideal.span {(p : C)} := by
    simpa only [map_natCast] using! completionPrincipal_maximalIdeal A (p : A) hm
  exact principalLocal_charZero_domain C p hp hmax

include hm in
theorem completionPrincipal_noetherian : IsNoetherianRing C := by
  letI : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  exact AdicCompletion.isNoetherianRing_of_noetherian_quotient (maximalIdeal A)
    (principalMaximal_finitelyGenerated A (p : A) hm)

theorem completionPrincipal_dvr (f : AdicCompletion (maximalIdeal A) A →+* B) :
    letI := completionPrincipalDomain A B p hp hm f
    IsDiscreteValuationRing C := by
  letI := completionPrincipalDomain A B p hp hm f
  letI := completionPrincipalLocalRing A (p : A) hm
  letI := completionPrincipal_noetherian A p hm
  letI := RingHom.charZero f
  have hmax : maximalIdeal C = Ideal.span {(p : C)} := by
    simpa only [map_natCast] using! completionPrincipal_maximalIdeal A (p : A) hm
  have hnot : ¬ IsField C := by
    intro hfield
    have hz : Ideal.span {(p : C)} = ⊥ :=
      hmax.symm.trans ((IsLocalRing.isField_iff_maximalIdeal_eq).mp hfield)
    exact (Nat.cast_ne_zero.mpr hp) (Ideal.span_singleton_eq_bot.mp hz)
  have hprincipal : (maximalIdeal C).IsPrincipal := by
    rw [hmax]
    infer_instance
  exact ((IsDiscreteValuationRing.TFAE C hnot).out 5 1).mp hprincipal
end VasiuICM
#print axioms VasiuICM.completionPrincipalDomain
#print axioms VasiuICM.completionPrincipal_noetherian
#print axioms VasiuICM.completionPrincipal_dvr
