# Completed first-bad-stage run report

Date: 2026-07-15

## 1. Completed stage tower

`RequestProject/Conditional/CompletedFirstBadStage.lean` defines
`CompletedSelectedStageTowerData`.  It records, over one fixed completed base,
the finite, normal, local, faithful selected completed stages; their transition
maps; compatible sections; the stage-zero equivalence; and the actual adjacent
dichotomy.  Its abbreviations/fields provide `CompletedStage`,
`SelectedCompletedStage`, `completedStageMap`, and `completedStageSection`.

The tower is an input interface for the output of the previously verified
completion, henselian decomposition, and selected-factor construction.  It does
not posit a Kummer equation, a quadratic generator, parity, or an étaleness
conclusion.

## 2. Selected-factor transition maps

The tower carries actual `R`-algebra transition maps and the equation
`completedStageSection (i+1) ∘ completedStageMap i = completedStageSection i`.
The underlying one-stage factor selection and actual section are the previously
proved `selectedFactorIndex`, `SelectedCompletedFactor`,
`selectedCompletedFactorSection`, and
`selectedCompletedFactorSection_comp`.

## 3. First bad index

`selectedStageEtale` is defined exactly as `Algebra.Etale R` for a selected
completed stage.  `selectedStageEtale_zero` is proved from `zeroEquiv`.

For the finite final-stage proof, destructing the tower length reduces a
nonzero final stage to `i+1`; this stage is used as the bad stage under the
contradictory assumption that the final stage is not étale.  This is sufficient
because the actual adjacent dichotomy applies at every positive stage.  A
separate least-index witness is therefore not needed by the kernel proof.

## 4. Strict-henselian triviality at the preceding stage

The standard interface `StrictHenselianEtaleLocalTrivialityPackage` remains
available.  The completed theorem does not need to invoke it: the already proved
adjacent dichotomy has eliminated the split and trivial-action alternatives
before this assembly.  Thus the proof is shorter than the paper-level least-bad
presentation while using its stronger verified adjacent input.

## 5. Exclusion of split and trivial-action cases

This occurs inside the previously proved
`selectedCompletedAdjacent_trivial_or_quadratic`.  Its étale arm includes both
the two-factor split case and the one-factor trivial-action case.  In
`firstBadStage_has_actualQuadraticGenericFiber`, that arm contradicts badness.

## 6. Actual quadratic generic fibre

`firstBadStage_has_actualQuadraticGenericFiber` is proved.  It extracts the
nonempty `QuadraticGenericFiberData` arm from the actual adjacent dichotomy; no
quadratic data or generator is independently assumed.

## 7. Étaleness away from the uniformizer

`EtaleAwayFromUniformizer R E π` is defined using the precise localization-away
algebra map and `Algebra.Etale`.

`CompletedTowerEtaleAwayStabilityPackage` is the narrow external interface for
the standard propagation through invariant stages, completed base change,
finite products, and selected factors.  It contains only this stability result,
not parity or the desired local étaleness conclusion.

## 8. Horizontal parity

`HorizontalQuadraticRamificationPackage R E` is the precise remaining standard
height-one input: odd multiplicity at a horizontal prime forces failure of
étaleness away from the vertical prime.  This isolates the localization/DVR
comparison needed to connect the actual quadratic generic fibre to the already
verified Kummer valuation obstruction.

`horizontalEven_of_etaleAwayUniformizer` is proved by contradiction from that
local ramification test and actual away-from-uniformizer étaleness.  Horizontal
parity is a theorem, not a field supplied to the completed-cover theorem.

## 9. Constructed `ActualSectionedQuadraticNormalizationData`

`actualSectionedQuadraticData_of_stage` is proved.  It derives:

- the vertical uniformizer and primality;
- irreducibility after mapping to the DVR;
- stage finiteness;
- normality and domain instances;
- the compatible selected-stage section;
- the actual quadratic generic fibre; and
- the proved horizontal parity.

No field restates étaleness.

## 10. Invocation of the sectioned quadratic theorem

`selectedStageEtale_of_positive` invokes the verified
`sectioned_quadratic_normalization_isEtale` with `IsUnit (2 : R)` and the
assembled actual data.  Its conclusion contradicts badness.

## 11. Completed-cover theorem status

`sectioned_finite_twoGroup_completedCover_isEtale` is **proved**.  It treats
stage zero by the base equivalence and every positive final stage by the actual
adjacent dichotomy, propagated generic étaleness, horizontal parity, and the
sectioned quadratic normalization theorem.

## 12. Descent to the original branch

Not undertaken because the stopping rule was reached at the principal completed
cover theorem.  Mathlib does not currently expose the required faithfully-flat
étale descent statement in a directly applicable affine-algebra form; this
would require a separate narrow standard descent interface or a development of
finite-presentation and cotangent-complex descent.

## 13. `WittLiftToCoverData`

Not defined in this run because the stopping rule was reached at the principal
target.  No surrogate Kummer lift was introduced.

## 14. Componentwise Kummer surrogate

The new preferred dependency chain in `CompletedFirstBadStage.lean` does not
import or use `OneKummerLiftPerVerticalComponent` or
`ComponentwiseKummerInput.lean`.  The historical file remains untouched.

## 15. External packages used

- `CompletedSelectedStageTowerData`: output interface for the already developed
  completed selected tower and actual adjacent dichotomy;
- `CompletedTowerEtaleAwayStabilityPackage`: standard stability of étaleness
  away from the vertical element through the constructions in the tower;
- `HorizontalQuadraticRamificationPackage`: the exact height-one
  localization/DVR ramification implication.

The last two are the precise standard theorems unavailable in directly usable
Mathlib form after searches of localization, étale-locus, invariant, and
faithfully-flat APIs.  Neither asserts parity or local étaleness.

## 16. Exact axioms

Kernel axiom verification for
`sectioned_finite_twoGroup_completedCover_isEtale` and
`selectedStageEtale_of_positive` reports exactly:

- `propext`;
- `Classical.choice`;
- `Quot.sound`.

No project-specific axiom is used.

## 17. Full build result

Full project build succeeds: **8,084 jobs**.

## 18. Source scan

`RequestProject/**/*.lean` contains no declaration-level `sorry` or `admit`, no
custom `axiom`, no unsafe declaration, and no `@[implemented_by]` declaration.
The new theorem file is imported by `RequestProject/Main.lean`.
