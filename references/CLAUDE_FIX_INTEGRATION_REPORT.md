# Claude fix integration report

1. **Universal local-ring `Algebra.Etale` rejected.** The original statement was not
   retained: finite presentation can fail after localization at a prime.
2. **Final weaker theorem.** The preferred interface is
   `UnramifiedEssFiniteTypeAwayToPrimeLocalizationPackage.at_primes`, constructed by
   `unramifiedEssFiniteTypeAwayToPrimeLocalizationPackage`.
3. **Mathlib APIs used.** The proof uses
   `IsLocalization.AtPrime.isUnit_to_map_iff`,
   `IsLocalization.localizationAlgebraOfSubmonoidLe`,
   `IsLocalization.localization_isScalarTower_of_submonoid_le`,
   `IsLocalization.isLocalization_of_submonoid_le`,
   `Algebra.FormallyUnramified.{of_isLocalization,comp,of_restrictScalars}`, and
   `Algebra.EssFiniteType.{of_isLocalization,comp,of_comp}`.
4. **Instance repair.** Duplicate target algebra structures from the candidate were
   removed so canonical localization scalar actions were used. Explicit target rings
   were added to both `EssFiniteType.of_isLocalization` applications.
5. **Special fibre.** `isReduced_specialFibre_of_formallyUnramified_essFiniteType`
   base-changes to `(A/I) ⊗[A] B`, applies
   `Algebra.FormallyUnramified.isReduced_of_field`, and transports reducedness through
   `Algebra.TensorProduct.comm` and
   `Algebra.TensorProduct.quotIdealMapEquivTensorQuot`.
6. **Horizontal parity.** The weak square obstruction, package constructor,
   horizontal conjunction, odd-multiplicity contradiction, and source-derived parity
   theorem all compile.
7. **Local notion audit.** See `LOCAL_ETALE_NOTION_AUDIT.md`; the broader interface was
   then refactored as recorded in `ETALE_AT_PRIME_REFACTOR_REPORT.md`.
8. **Build.** Full `lake build`: success, 8095 jobs.
9. **Axioms.** Every mandatory Prompt 1 target prints only `propext`,
   `Classical.choice`, and `Quot.sound`.
10. **Source hygiene.** There are no executable `sorry` or `admit`, no custom axioms,
    no `unsafe`, and no `implemented_by`. The scan still reports the pre-existing
    `all_goals try exact?` in `Conditional/HenselianFactorTransitivity.lean`; it is a
    resolved tactic probe, not a candidate placeholder.

## Checked API directions

The relevant checked signatures establish that
`quotIdealMapEquivTensorQuot B I` has the quotient/tensor orientation requiring
`.symm` after tensor commutation, while `TensorProduct.comm A (A/I) B` swaps the two
tensor factors. `of_restrictScalars R Rp EP` derives formal unramifiedness over `Rp`
from the `R` result and a scalar tower; `EssFiniteType.of_comp R Rp EP` has the
analogous direction.
