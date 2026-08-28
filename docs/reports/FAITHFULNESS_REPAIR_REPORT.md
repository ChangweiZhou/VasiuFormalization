# Faithfulness repair report

## 1. Removed evaluation-faithfulness assumptions

The `[FaithfulSMul R V]` parameter was removed from `RawCompletedStageSystem`,
`RawCompletedTwoGroupStageSystem`, and their preferred relative namespace
contexts.  The explicit `FaithfulSMul Sᵢ V` argument was removed from
`relativeAdjacentAlternative_of_rawSystem`.  The bare raw-system constructor
that incorrectly populated `stageFaithful` from the section was removed.  It is
replaced by `completedSelectedStageTowerData_of_twoGroupRawSystem`, whose
bounded `stageFaithful` field is populated from relative structural data.

## 2. Factor faithfulness from transitivity

`factor_faithful_of_pretransitive` is proved in
`Conditional/HenselianFactorTransitivity.lean`.  It propagates equality of a
base element from one factor to every factor by pretransitivity, uses the
product decomposition to recover equality in the total algebra, and then uses
faithfulness of that total algebra.

`selectedFactor_faithful_of_pretransitive` specializes this theorem to the
factor chosen by an algebra-valued local point.  No map to `V` occurs in the
proof of faithfulness.

## 3. Refactored adjacent dichotomy

`selectedCompletedAdjacent_trivial_or_quadratic` no longer assumes
`FaithfulSMul R V`.  It derives pretransitivity from the invariant-ring identity
and total faithfulness and uses structural selected-factor faithfulness in both
factor-count branches.

## 4. Stage-faithfulness induction

`selectedStageFaithful_of_relativeSystem` proves faithfulness of every bounded
selected stage.  At zero it uses `zeroEquiv`.  At a successor it obtains
faithfulness of the relative selected factor from transitivity, transports it
across `relativeSelectedEquivNextSelectedOverBase`, and composes injective
structural algebra maps.  `completedSelectedStageTowerData_of_twoGroupRawSystem`
uses this theorem to construct the actual bounded selected tower.

## 5. New relative-alternative signature

`relativeAdjacentAlternative_of_rawSystem (hi) (hTwoR)` has no faithfulness
hypothesis involving `V`.  Its required `FaithfulSMul Sᵢ Sᵢ₁` instance is
`relativeNextSelected_faithful`, transported from the actual relative factor.

## 6. Completed-base adapter status

`GSTCompletedLocalBaseData.evaluationAlgebra` installs the algebra structure on
`V` induced by `evaluation`.  It does not construct a faithful-smul instance,
prove evaluation injective, or extend evaluation to a fraction ring.

## 7. Remaining faithfulness assumptions

A repository search finds one executable `FaithfulSMul R V`: the standalone
legacy theorem `selectedFactor_faithful`, whose explicit injectivity hypothesis
makes it mathematically correct.  It is not used in the repaired completed-local
preferred chain.  There is no executable occurrence of
`FaithfulSMul (T.SelectedCompletedStage i) V`.

## 8. Axioms

The repaired required declarations use only:

- `propext`
- `Classical.choice`
- `Quot.sound`

## 9. Full build

`lake build` completed successfully: 8091 jobs.

## 10. Repository-wide source hygiene

No executable `sorry`, `admit`, custom `axiom`, `unsafe` declaration, or
`@[implemented_by]` occurs.  Searches mentioning `sorry` in prose were ignored.
The preferred completed-local dependency chain contains no evaluation
faithfulness assumption.
