import RequestProject.Vasiu.RegularPrincipalLocalDomain
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Submodule

/-! # The actual localization at a regular principal prime is a DVR

No domain hypothesis is imposed on the source chart ring. The proof first
uses the actual localized regular parameter and local Krull intersection.
-/

noncomputable section
open IsLocalRing nonZeroDivisors

namespace VasiuICM

variable {R : Type*} [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) [I.IsPrime] {t : R}

theorem regularPrincipalPrimeLocalization_maximalIdeal (hI : I = Ideal.span {t}) :
    maximalIdeal (Localization.AtPrime I) =
      Ideal.span {algebraMap R (Localization.AtPrime I) t} := by
  calc
    maximalIdeal (Localization.AtPrime I) = I.map (algebraMap R (Localization.AtPrime I)) :=
      Localization.AtPrime.map_eq_maximalIdeal.symm
    _ = (Ideal.span {t}).map (algebraMap R (Localization.AtPrime I)) :=
      congrArg (fun J : Ideal R => J.map (algebraMap R (Localization.AtPrime I))) hI
    _ = Ideal.span {algebraMap R (Localization.AtPrime I) t} := by
      rw [Ideal.map_span, Set.image_singleton]

theorem regularPrincipalPrimeLocalization_parameter_regular (ht : t ∈ nonZeroDivisors R) :
    algebraMap R (Localization.AtPrime I) t ∈ nonZeroDivisors (Localization.AtPrime I) :=
  IsLocalization.nonZeroDivisors_le_comap I.primeCompl (Localization.AtPrime I) ht

/-- The original chart's localized ring is a domain, proved rather than assumed. -/
theorem regularPrincipalPrimeLocalization_isDomain
    (ht : t ∈ nonZeroDivisors R) (hI : I = Ideal.span {t}) : IsDomain (Localization.AtPrime I) :=
  isDomain_of_regular_principal_maximal
    (regularPrincipalPrimeLocalization_parameter_regular I ht)
    (regularPrincipalPrimeLocalization_maximalIdeal I hI)

/-- The literal localization at the actual prime ideal is a DVR. -/
theorem regularPrincipalPrimeLocalization_isDiscreteValuationRing
    (ht : t ∈ nonZeroDivisors R) (hI : I = Ideal.span {t}) :
    letI := regularPrincipalPrimeLocalization_isDomain I ht hI
    IsDiscreteValuationRing (Localization.AtPrime I) := by
  letI := regularPrincipalPrimeLocalization_isDomain I ht hI
  exact isDiscreteValuationRing_of_regular_principal_maximal
    (regularPrincipalPrimeLocalization_parameter_regular I ht)
    (regularPrincipalPrimeLocalization_maximalIdeal I hI)

end VasiuICM

#print axioms VasiuICM.regularPrincipalPrimeLocalization_isDomain
#print axioms VasiuICM.regularPrincipalPrimeLocalization_isDiscreteValuationRing
