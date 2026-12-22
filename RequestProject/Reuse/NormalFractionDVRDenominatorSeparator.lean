import RequestProject.Reuse.NormalLocalDenominatorDVR
import RequestProject.Reuse.NormalFractionAssociatedDenominator
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! A denominator-associated prime gives an actual DVR localization detecting
the original failure of divisibility. The prime and its local DVR structure are
produced, not supplied as extension assumptions. -/
noncomputable section
open IsLocalRing
namespace VasiuICM.NormalFractionSeparator
variable (A : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]

theorem localization_not_mem_principal_of_denominator
    (q : Ideal A) [q.IsPrime] (a b : A)
    (hden : ∀ r : A, r * b ∈ Ideal.span {a} → r ∈ q) :
    algebraMap A (Localization.AtPrime q) b ∉
      Ideal.span {algebraMap A (Localization.AtPrime q) a} := by
  intro hb
  have hmap : (Ideal.span ({a} : Set A)).map
      (algebraMap A (Localization.AtPrime q)) =
      Ideal.span {algebraMap A (Localization.AtPrime q) a} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← hmap] at hb
  obtain ⟨s, hs, hsb⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl
      (Localization.AtPrime q) (Ideal.span {a}) b).mp hb
  exact hs (hden s hsb)

theorem localization_denominator_colon
    (q : Ideal A) [q.IsPrime] (a c : A)
    (hqc : ∀ r : A, r ∈ q ↔ r * c ∈ Ideal.span {a}) :
    ∀ m ∈ maximalIdeal (Localization.AtPrime q),
      ∃ k : Localization.AtPrime q,
        k * algebraMap A (Localization.AtPrime q) a =
          algebraMap A (Localization.AtPrime q) c * m := by
  intro m hm
  rw [← Localization.AtPrime.map_eq_maximalIdeal] at hm
  obtain ⟨⟨n, s⟩, hns⟩ :=
    (IsLocalization.mem_map_algebraMap_iff q.primeCompl (Localization.AtPrime q)).mp hm
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp ((hqc n).mp n.property)
  refine ⟨IsLocalization.mk' (Localization.AtPrime q) k s, ?_⟩
  apply (IsLocalization.map_units (Localization.AtPrime q) s).mul_right_cancel
  calc
    (IsLocalization.mk' (Localization.AtPrime q) k s *
        algebraMap A (Localization.AtPrime q) a) * algebraMap A (Localization.AtPrime q) s =
      (IsLocalization.mk' (Localization.AtPrime q) k s *
        algebraMap A (Localization.AtPrime q) s) * algebraMap A (Localization.AtPrime q) a := by ring
    _ = algebraMap A (Localization.AtPrime q) k * algebraMap A (Localization.AtPrime q) a := by
      rw [IsLocalization.mk'_spec]
    _ = algebraMap A (Localization.AtPrime q) (n * c) := by rw [← map_mul, hk]
    _ = algebraMap A (Localization.AtPrime q) c * (m * algebraMap A (Localization.AtPrime q) s) := by
      rw [hns, map_mul, mul_comm]
    _ = (algebraMap A (Localization.AtPrime q) c * m) *
        algebraMap A (Localization.AtPrime q) s := by ring

theorem exists_dvr_denominator_separator
    (a b : A) (ha : a ≠ 0) (hb : b ∉ Ideal.span {a}) :
    ∃ q : Ideal A, ∃ hq : q.IsPrime,
      @IsDiscreteValuationRing (Localization.AtPrime q) _
        (IsLocalization.isDomain_of_local_atPrime hq) ∧
      algebraMap A (Localization.AtPrime q) b ∉
        Ideal.span {algebraMap A (Localization.AtPrime q) a} := by
  obtain ⟨q, hq, c, hc, hqc, hqb⟩ := exists_associated_denominator_prime A a b hb
  letI : q.IsPrime := hq
  letI : IsIntegrallyClosed (Localization.AtPrime q) :=
    isIntegrallyClosed_of_isLocalization (Localization.AtPrime q)
      q.primeCompl q.primeCompl_le_nonZeroDivisors
  letI : FaithfulSMul A (Localization.AtPrime q) := IsLocalization.AtPrime.faithfulSMul (S := Localization.AtPrime q) A q
  have haL : algebraMap A (Localization.AtPrime q) a ≠ 0 :=
    fun h => ha ((FaithfulSMul.algebraMap_injective A (Localization.AtPrime q))
      (by simpa using! h))
  have hcL := localization_not_mem_principal_of_denominator A q a c
    (fun r hr => (hqc r).mpr hr)
  have hdvr := dvr_of_denominator (Localization.AtPrime q)
    (algebraMap A (Localization.AtPrime q) a) (algebraMap A (Localization.AtPrime q) c)
    haL hcL (localization_denominator_colon A q a c hqc)
  exact ⟨q, hq, hdvr, localization_not_mem_principal_of_denominator A q a b hqb⟩

end VasiuICM.NormalFractionSeparator
#print axioms VasiuICM.NormalFractionSeparator.localization_not_mem_principal_of_denominator
#print axioms VasiuICM.NormalFractionSeparator.localization_denominator_colon
#print axioms VasiuICM.NormalFractionSeparator.exists_dvr_denominator_separator
