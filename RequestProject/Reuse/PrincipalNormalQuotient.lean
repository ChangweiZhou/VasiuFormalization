import RequestProject.Reuse.PrincipalNormalCoordinates
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
namespace VasiuICM
open scoped Pointwise
variable (A L T : Type*) [CommRing A] [AddCommGroup L] [Module A L]
  [AddCommGroup T] [Module A T] (E : A)

def principalNormalQuotientProjection : (L × T) →ₗ[A] QuotSMulTop E T :=
  (E • (⊤ : Submodule A T)).mkQ.comp (LinearMap.snd A L T)

theorem principalNormalQuotientProjection_surjective :
    Function.Surjective (principalNormalQuotientProjection A L T E) := by
  intro q
  obtain ⟨t, ht⟩ := Submodule.mkQ_surjective (E • (⊤ : Submodule A T)) q
  exact ⟨(0,t), ht⟩

theorem principalNormalQuotientProjection_ker :
    LinearMap.ker (principalNormalQuotientProjection A L T E) =
      LinearMap.range (principalNormalMap A L T E) := by
  ext z
  change (Submodule.Quotient.mk z.2 : QuotSMulTop E T) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, principalNormalMap_mem_range]
  rw [Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]

def principalNormalQuotientEquiv :
    ((L × T) ⧸ LinearMap.range (principalNormalMap A L T E)) ≃ₗ[A] QuotSMulTop E T :=
  (Submodule.quotEquivOfEq _ _ (principalNormalQuotientProjection_ker A L T E).symm).trans
    ((principalNormalQuotientProjection A L T E).quotKerEquivOfSurjective
      (principalNormalQuotientProjection_surjective A L T E))

theorem principalNormalQuotientEquiv_mk (z : L × T) :
    principalNormalQuotientEquiv A L T E (Submodule.Quotient.mk z) =
      (Submodule.Quotient.mk z.2 : QuotSMulTop E T) := rfl

end VasiuICM
