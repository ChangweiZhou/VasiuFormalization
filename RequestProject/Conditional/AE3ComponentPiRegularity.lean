import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import RequestProject.Conditional.AE3PiLocalizationBase

/-!
# Regularity of the uniformizer on the component bases

The component ideals in Vasiu §4.3.6(3) are intersections of minimal
primes.  This has two consequences needed by the componentwise generic-fibre
construction:

* every component quotient is reduced; and
* every non-zero-divisor of the ambient ring remains a non-zero-divisor in a
  component quotient.

Applied to the image of the uniformizer, the second point combines with
flatness of the ambient `O`-algebra.  In particular, it does not require
flatness of the quotient `R / I_i` over `O`.
-/

namespace VasiuICM

universe u v

namespace QuotientBaseGeometry

variable {R : Type u} [CommRing R]

/-- An intersection of minimal primes is a radical ideal. -/
theorem IsCodimensionZeroComponentIdeal.isRadical {I : Ideal R}
    (hI : IsCodimensionZeroComponentIdeal I) : I.IsRadical := by
  obtain ⟨S, hS, rfl⟩ := hI
  rw [sInf_eq_iInf']
  apply Ideal.isRadical_iInf
  intro p
  exact (Ideal.IsMinimalPrime.isPrime (hS p.2)).isRadical

/-- The quotient by an intersection of minimal primes is reduced. -/
theorem IsCodimensionZeroComponentIdeal.isReduced_quotient {I : Ideal R}
    (hI : IsCodimensionZeroComponentIdeal I) : IsReduced (R ⧸ I) :=
  (Ideal.isRadical_iff_quotient_reduced I).mp hI.isRadical

/-- A non-zero-divisor remains a non-zero-divisor after quotienting by an
intersection of minimal primes. -/
theorem IsCodimensionZeroComponentIdeal.quotient_mk_mem_nonZeroDivisors
    {I : Ideal R} (hI : IsCodimensionZeroComponentIdeal I) {r : R}
    (hr : r ∈ nonZeroDivisors R) :
    Ideal.Quotient.mk I r ∈ nonZeroDivisors (R ⧸ I) := by
  rw [mem_nonZeroDivisors_iff_right]
  rintro ⟨a⟩ ha
  change Ideal.Quotient.mk I a * Ideal.Quotient.mk I r = 0 at ha
  change Ideal.Quotient.mk I a = 0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at ha
  rw [Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨S, hS, hIS⟩ := hI
  rw [hIS, Ideal.mem_sInf] at ha ⊢
  intro p hp
  have hpmin : p ∈ minimalPrimes R := hS hp
  have hprime : p.IsPrime := Ideal.IsMinimalPrime.isPrime hpmin
  have hr_not_mem : r ∉ p := by
    intro hrp
    exact Set.disjoint_left.mp
      (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hpmin) hrp hr
  exact (hprime.mem_or_mem (ha hp)).resolve_right hr_not_mem

variable {Index : Type v}

/-- Every component quotient in a `ComponentIdealFamily` is reduced.  A caller
that needs the typeclass can install this theorem locally with `letI`. -/
theorem ComponentIdealFamily.isReduced_componentBase
    (I : ComponentIdealFamily R Index) (i : Index) :
    IsReduced (componentBase I.ideal i) :=
  (I.ideal_isCodimensionZeroComponent i).isReduced_quotient

/-- The uniformizer is regular on every component quotient.  Flatness is used
only on the ambient `O`-algebra `R`; no flatness assumption on `R / I_i` is
needed. -/
theorem ComponentIdealFamily.pi_mem_nonZeroDivisors_componentBase
    {O : Type u} [CommRing O] [IsDomain O] [Algebra O R] [Module.Flat O R]
    (I : ComponentIdealFamily R Index) {pi : O} (hpi : Irreducible pi) (i : Index) :
    algebraMap O (componentBase I.ideal i) pi ∈
      nonZeroDivisors (componentBase I.ideal i) := by
  change Ideal.Quotient.mk (I.ideal i) (algebraMap O R pi) ∈
    nonZeroDivisors (R ⧸ I.ideal i)
  exact (I.ideal_isCodimensionZeroComponent i).quotient_mk_mem_nonZeroDivisors
    (PiLocalizationBase.pi_mem_nonZeroDivisors_of_flat hpi.ne_zero R)

end QuotientBaseGeometry

end VasiuICM
