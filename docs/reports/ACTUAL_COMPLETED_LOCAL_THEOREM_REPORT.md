# Actual completed-local theorem report

## Status

Prompt 1 is complete. Prompt 2 is not complete, and the principal theorem
`sectioned_finite_twoGroup_completedCover_isEtale_actual` has not been claimed.

The former bottom-base transport blocker is resolved in
`Conditional/BottomBaseTransport.lean`. The exact remaining Prompt 2 blockers
are now:

1. odd UFD square-class localization and fraction-field compatibility under
   localization;
2. normality pullback of the adjusted root; and
3. localization commuting with tame invariants, including the selected-factor
   localization comparison needed for stagewise étale-away propagation.

## 1. Structural stage faithfulness

Stage faithfulness is derived structurally by
`factor_faithful_of_pretransitive`, `relativeNextSelected_faithful`, and
`selectedStageFaithful_of_relativeSystem`. Sections to `V` are not used to prove
injectivity.

## 2. Derived relative alternatives

`completedSelectedStageTowerData_of_twoGroupRawSystem` constructs the selected
stage family from raw stages. `all_relativeAdjacentAlternatives` derives each
relative adjacent alternative; it is not stored as an input conclusion.

## 3. Bottom-base transport — verified

`Conditional/BottomBaseTransport.lean` proves:

- `baseEquiv_symm_apply` and `baseEquiv_algebraMap_apply`;
- `fractionRingBaseEquivToBottom` and its integral-element formula;
- `fractionRing_baseMap_compatibility`;
- the transported square equation `transportBase_root_sq`;
- the transported adjoin-generation statement `transportBase_generates`;
- `QuadraticGenericFiberData.transportBaseEquivToBottom`;
- `QuadraticGenericFiberData.transportBaseAndTargetEquiv`;
- `firstBadStage_has_bottomQuadraticGenericFiber`; and
- `exists_firstBadStage_with_bottomQuadraticGenericFiber`.

The least-bad-stage theorem explicitly returns preceding-stage étaleness,
target-stage non-étaleness, the strict-henselian preceding-stage equivalence,
and genuine quadratic generic-fibre data over the bottom base.

## 4. Étale-away propagation — incomplete

Atomic transport declarations exist under `EtaleAwayFromUniformizer`:
`of_equiv`, `baseChange`, `comp`, `fixedSubalgebra`, `productFactor`, and
`selectedFactor`.

The full `etaleAway_propagates_to_selectedStage` theorem remains blocked by a
localized tame-invariants equivalence and the comparison of localized raw-stage
product factors with localized selected factors.

## 5. Horizontal localization — deprecated conditional path

`ActualHeightOneQuadraticLocalizationInput.localize` already supplies a
`LocalOddSquareclassWitness` containing the prime, unit, adjusted root, residue
field fact, maximal-ideal membership, square equation, and local étaleness.
Consequently:

- `exists_local_odd_squareclass`,
- `exists_local_root_sq_prime_mul_unit_of_odd_multiplicity`, and
- `adjustedLocalRoot_mem_normalLocalization`

are conditional projection wrappers. The last currently proves only
`Nonempty B` because `y : B` is supplied as input.

`quadratic_oddMultiplicity_not_etaleAway` and
`horizontalEven_of_etaleAwayUniformizer_actual` are verified assemblies
conditional on that conclusion-bearing input; they are not source-derived
horizontal localization. See `HORIZONTAL_LOCALIZATION_DEPENDENCY_AUDIT.md`.

## 6. Principal theorem

Not proved. No conditional wrapper is presented as
`sectioned_finite_twoGroup_completedCover_isEtale_actual`.

## 7. Remaining standard inputs

The development still uses standard external interfaces including
`HenselianFiniteAlgebraDecomposition`, normal-factor inheritance,
`StrictHenselianEtaleLocalTrivialityPackage`, and
`TameFiniteEtaleInvariantPackage`. The historical
`ActualHeightOneQuadraticLocalizationInput` is not accepted as a standard input
for the requested principal theorem and must be replaced on the preferred path.

## 8. Verification

The Prompt 1 principal declarations use only `propext`, `Classical.choice`, and
`Quot.sound`. The full project builds successfully. Source scans find no
executable `sorry`, `admit`, custom axiom, `unsafe` declaration, or
`@[implemented_by]`.

## 2026-07-21 localized propagation update

Prompt 1's actual product-factor path is now proved. Prompt 2 constructs the actual localized action but cannot identify the localized lower raw stage with the fixed subalgebra from the present `Algebra.IsInvariant` hypothesis, which lacks injectivity. Details are in `ACTUAL_COMPLETED_LOCAL_THEOREM_FINAL_AUDIT.md` and `LOCALIZED_TOWER_PROPAGATION_REPORT.md`.

## Supersession notice — 2026-07-22

Earlier statements that actual one-step descent, reverse étale-away propagation, or the source-derived completed local theorem were blocked are superseded. `ActualEtaleAwayPropagation.lean` proves propagation through all raw stages and actual selected factors, and `SourceDerivedCompletedLocalTheorem.lean` proves `sectioned_finite_twoGroup_completedCover_isEtale_actual`. The narrow standard product and invariant packages remain explicit inputs; construction of the geometric GST raw tower remains outside this result.
