# GST finite level from Witt density report

The preferred finite-level route is implemented in `Conditional/GSTFiniteLevelFromWittDensity.lean`.

- `Verified.etaleAtPrime_of_le` proves generalization stability from openness of Mathlib's étale locus, with the prime-order orientation checked through `PrimeSpectrum.le_iff_specializes`.
- `Verified.exists_prime_over_specialization` is a direct wrapper around Mathlib's integral going-up theorem and returns inclusion, primality, and contraction.
- `SpecialFibreComponentPackage` is the permitted narrow fallback for the standard minimal-prime/irreducible-component correspondence. It mentions no Witt point, cover, Galois group, or étaleness.
- `wittLift_meets_minimalPrimeComponent` applies density to that component and extracts a genuine `WittLiftPointData`, proving only containment of primes.
- `allVerticalBranchesEtale_of_density_and_wittLifts` performs going-up to the Witt reduction prime, consumes genuine `WittLiftToCoverData`, propagates by Galois transitivity, and generalizes étaleness back to the component's generic branch.
- `gst_preabelian_finiteLevel_of_density_wittLifts_and_purity` invokes the established purity elimination theorem and uses the finite-Galois module-finiteness field.

The new preferred theorem contains no `OneKummerLiftPerVerticalComponent`, `LocalKummerPresentation`, or `genericLift`. The old Kummer route remains available only as a superseded historical restricted route. The full project builds successfully and the new modules contain no `sorry`, `admit`, `unsafe`, or `implemented_by`.
