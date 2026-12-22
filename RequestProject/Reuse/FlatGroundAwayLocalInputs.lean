import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-! The actual regular-element inputs for generic-open descent are produced
from flatness over the original domain, not assumed for affine charts. -/
noncomputable section
namespace VasiuICM
variable (O A : Type*) [CommRing O] [IsDomain O] [CommRing A]
  [Algebra O A] [Module.Flat O A]

theorem flatGround_mem_nonZeroDivisors (pi : O) (hpi : pi ≠ 0) :
    algebraMap O A pi ∈ nonZeroDivisors A := by
  rw [mem_nonZeroDivisors_iff_right]
  intro a ha
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors
    (M := A) (mem_nonZeroDivisors_of_ne_zero hpi)
  apply hreg
  simpa only [Algebra.smul_def, mul_zero, mul_comm, zero_mul] using! ha

theorem flatGround_away_injective (pi : O) (hpi : pi ≠ 0) :
    Function.Injective (algebraMap A (Localization.Away (algebraMap O A pi))) := by
  apply IsLocalization.injective (M := Submonoid.powers (algebraMap O A pi)) (Localization.Away (algebraMap O A pi))
  exact Submonoid.powers_le.mpr (flatGround_mem_nonZeroDivisors O A pi hpi)

theorem flatGround_atPrime_ne_zero (pi : O) (hpi : pi ≠ 0)
    (m : Ideal A) [m.IsPrime] :
    algebraMap A (Localization.AtPrime m) (algebraMap O A pi) ≠ 0 := by
  apply nonZeroDivisors.ne_zero
  exact IsLocalization.nonZeroDivisors_le_comap m.primeCompl (Localization.AtPrime m)
    (flatGround_mem_nonZeroDivisors O A pi hpi)
end VasiuICM
#print axioms VasiuICM.flatGround_mem_nonZeroDivisors
#print axioms VasiuICM.flatGround_away_injective
#print axioms VasiuICM.flatGround_atPrime_ne_zero
