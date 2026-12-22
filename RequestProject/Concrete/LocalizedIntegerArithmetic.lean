import RequestProject.Concrete.LocalizedIntegers
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

set_option autoImplicit false
noncomputable section
namespace VasiuICM
open IsLocalRing
variable (p : ℕ) (hp : p.Prime)

theorem intLocalizedAt_charZero : CharZero (IntLocalizedAt p hp) :=
  charZero_of_injective_algebraMap (intLocalizedAt_structureMap_injective p hp)

theorem intPrimeIdeal_ne_bot : intPrimeIdeal p hp ≠ ⊥ := by
  intro h
  have hz : (p : ℤ) = 0 := Ideal.span_singleton_eq_bot.mp h
  exact hp.ne_zero (by exact_mod_cast hz)

theorem intLocalizedAt_discreteValuationRing : IsDiscreteValuationRing (IntLocalizedAt p hp) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ
    (intPrimeIdeal_ne_bot p hp) (IntLocalizedAt p hp)

theorem intLocalizedAt_maximalIdeal :
    maximalIdeal (IntLocalizedAt p hp) = Ideal.span {(p : IntLocalizedAt p hp)} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (intPrimeIdeal p hp) (IntLocalizedAt p hp)]
  simp only [intPrimeIdeal, Ideal.map_span, Set.image_singleton, map_natCast]

theorem intLocalizedAt_residue_charP : CharP (ResidueField (IntLocalizedAt p hp)) p := by
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  have hm : (p : IntLocalizedAt p hp) ∈ maximalIdeal (IntLocalizedAt p hp) := by
    rw [intLocalizedAt_maximalIdeal]
    exact Ideal.subset_span (by simp)
  have hz : residue (IntLocalizedAt p hp) (p : IntLocalizedAt p hp) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr hm
  simpa only [map_natCast] using! hz

end VasiuICM
#print axioms VasiuICM.intLocalizedAt_charZero
#print axioms VasiuICM.intLocalizedAt_discreteValuationRing
#print axioms VasiuICM.intLocalizedAt_maximalIdeal
#print axioms VasiuICM.intLocalizedAt_residue_charP
