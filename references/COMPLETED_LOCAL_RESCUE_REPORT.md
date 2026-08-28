# Actual completed local 2-group rescue report

Date: 2026-07-16

## Status

The principal theorem
`sectioned_finite_twoGroup_completedCover_isEtale_actual` is **not yet proved**.
This report does not identify the historical conditional theorem with that
actual theorem.

## Completed in this run

1. **Raw completed stage system.**
   `Conditional.RawCompletedStageSystem` now records raw finite semilocal stages,
   henselian decompositions, factor functoriality, normal local-factor packages,
   compatible sections and raw transition maps.  It contains no étaleness,
   parity, quadratic, or final-cover conclusion.

2. **Selected tower constructor.**
   `RawCompletedStageSystem.completedSelectedStageTowerData_of_rawSystem` is
   proved.  It derives locality, finiteness, domainhood, normality,
   faithfulness, selected transition maps, selected sections, compatibility,
   and the stage-zero equivalence from the raw system.  The former absolute
   `adjacentDichotomy` field was removed from
   `CompletedSelectedStageTowerData`.

3. **Atomic tame-invariant interface.**
   `Conditional.TameFiniteEtaleInvariantPackage` was added in the authorized
   general form using `FixedPoints.subalgebra`.  It mentions one finite étale
   algebra, one finite group action, and invertibility of the group order only.

4. **Reduced-special-fibre contradiction.**
   `Verified/QuadraticHorizontalParity.lean` proves:
   - `etale_quotient_map`, the quotient form of étale base change;
   - `isReduced_of_etale_field`;
   - `no_square_eq_prime_mul_unit_of_etale_localization`.

   The last theorem proves the requested radical-special-fibre argument without
   an explicit Kummer quotient: the mapped principal ideal is radical because
   its quotient is étale over a field and therefore reduced; a putative
   `y² = q u` forces `y = qb`, cancellation makes `q` a unit, contradicting
   membership in the maximal ideal.

5. **First-bad-stage interface cleanup.**
   `firstBadStage_has_actualQuadraticGenericFiber` now consumes an adjacent
   alternative explicitly rather than reading an absolute dichotomy from the
   selected-tower structure.  The historical assembly theorem remains clearly
   documented as conditional.

## Remaining construction

The exact remaining blocker is **construction of the actual relative adjacent
algebra and action**.  For each raw transition, the project still needs to
construct the order-two quotient action on the algebra over the *preceding
selected factor*, prove its invariant algebra is that preceding factor, and
relate its section-selected target to the next selected stage.  Existing
`selectedCompletedAdjacent_trivial_or_quadratic` applies once those actual
relative data and scalar-tower identifications are supplied, but the raw system
does not yet carry enough links from a `Verified.TwoGroupTower` and its
invariant-stage rings to these completed semilocal transitions.

Because that construction is absent, the following downstream items are also
not yet assembled:

- `relativeAdjacentAlternative_of_rawSystem`;
- tame propagation away from the uniformizer through the actual invariant
  stages and selected factors;
- odd-multiplicity localization and the adjusted root in the localized normal
  branch;
- choice of a prime above the horizontal prime and normality pullback;
- `quadratic_oddMultiplicity_not_etaleAway` and
  `horizontalEven_of_etaleAwayUniformizer_actual`;
- the final genuine first-bad-stage theorem.

Thus the stopping-rule blocker is the permitted first category: failure to
construct the actual relative adjacent algebra.

## External standard packages

The relevant standard interfaces currently present are:

- `HenselianFiniteAlgebraDecomposition`;
- `HenselianFactorFunctoriality`;
- `NormalLocalFactorPackage`;
- `StrictHenselianEtaleLocalTrivialityPackage`;
- `HeightOneLocalizationDVRPackage`;
- `ExcellentCompletedBaseChangePackage`;
- `ExcellentGenericNormalizationPackage`;
- `TameFiniteEtaleInvariantPackage`.

The historical `CompletedTowerEtaleAwayStabilityPackage` and
`HorizontalQuadraticRamificationPackage` remain only for compatibility with the
old conditional theorem; they are not accepted by any new actual theorem.

## Kernel and build verification

`#print axioms`/kernel verification for
`completedSelectedStageTowerData_of_rawSystem`, `etale_quotient_map`, and
`no_square_eq_prime_mul_unit_of_etale_localization` reports no axioms.

A full `lake build` succeeds with 8,089 jobs.  The new and modified Lean sources
contain no `sorry`, `admit`, custom `axiom`, unsafe declaration, or
`@[implemented_by]`.
