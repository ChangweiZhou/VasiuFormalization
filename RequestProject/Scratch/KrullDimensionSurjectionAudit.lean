import RequestProject.Reuse.PrimeHeightCompat
import Mathlib

/-!
# Pinned Mathlib audit: Krull dimension and surjections

This scratch module records exact useful signatures for the completed-local-ring
argument.  It is intentionally not imported by `RequestProject.Main`.

Answers:
* `ringKrullDim R : WithBot ENat` (displayed as `WithBot ℕ∞`).
* Mathlib has the weak quotient inequality `ringKrullDim_quotient_le`, and the
  strict one-step drop `ringKrullDim_quotient_succ_le_of_nonZeroDivisor` for a
  principal non-zero-divisor quotient.  More directly useful here is
  `ringKrullDim_succ_le_of_surjective`.
* `FiniteRingKrullDim R` is an abbreviation for the typeclass proposition
  `FiniteDimensionalOrder (PrimeSpectrum R)`; an explicit
  `ringKrullDim R < ⊤` hypothesis also suffices for our theorem.
* A surjection is identified with the quotient by its kernel using
  `RingHom.quotientKerEquivOfSurjective` or, for algebra maps,
  `Ideal.quotientKerAlgEquivOfSurjective`.
* Formal smoothness transports by `Algebra.FormallySmooth.of_equiv`; the
  bidirectional statement is `Algebra.FormallySmooth.iff_of_equiv`.
-/

#check ringKrullDim
#check Order.krullDim
#check Order.KrullDimLE
#check FiniteRingKrullDim
#check ringKrullDim_ne_top
#check ringKrullDim_lt_top
#check Ideal.primeHeight
#check Ideal.primeHeight_le_ringKrullDim
#check ringKrullDim_le_of_surjective
#check ringKrullDim_quotient_le
#check ringKrullDim_quotient
#check ringKrullDim_quotient_succ_le_of_nonZeroDivisor
#check ringKrullDim_succ_le_of_surjective
#check RingHom.ker
#check RingHom.ker_isPrime
#check RingHom.injective_iff_ker_eq_bot
#check RingHom.quotientKerEquivOfSurjective
#check RingHom.quotientKerEquivOfSurjective_apply_mk
#check Ideal.quotientKerAlgEquivOfSurjective
#check Ideal.quotientKerAlgEquivOfSurjective_mk
#check AlgEquiv.ofBijective
#check IsAdicComplete
#check IsLocalHom
#check Algebra.FormallySmooth.of_equiv
#check Algebra.FormallySmooth.iff_of_equiv
