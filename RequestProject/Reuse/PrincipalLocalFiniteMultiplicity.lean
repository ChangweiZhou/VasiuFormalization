import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

noncomputable section
namespace VasiuICM
open IsLocalRing
variable (A : Type*) [CommRing A] [IsLocalRing A]
variable (r : A) (hm : maximalIdeal A = Ideal.span {r})
variable [IsHausdorff (maximalIdeal A) A]

include hm in
theorem principalLocal_finiteMultiplicity (z : A) (hz : z ≠ 0) : FiniteMultiplicity r z := by
  by_contra h
  have hd := FiniteMultiplicity.not_iff_forall.mp h
  apply hz
  apply IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal A) A) z
  intro n
  rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top,
    hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact hd n

include hm in
theorem principalLocal_pow_mul_unit (z : A) (hz : z ≠ 0) :
    ∃ n : ℕ, ∃ u : A, IsUnit u ∧ z = r ^ n * u := by
  obtain ⟨u, hu, hnu⟩ := (principalLocal_finiteMultiplicity A r hm z hz).exists_eq_pow_mul_and_not_dvd
  refine ⟨multiplicity r z, u, ?_, hu⟩
  apply notMem_maximalIdeal.mp
  rw [hm, Ideal.mem_span_singleton]
  exact hnu
end VasiuICM
#print axioms VasiuICM.principalLocal_finiteMultiplicity
#print axioms VasiuICM.principalLocal_pow_mul_unit
