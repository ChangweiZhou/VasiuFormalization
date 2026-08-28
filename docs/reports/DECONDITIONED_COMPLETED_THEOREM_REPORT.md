# Deconditioned completed theorem report

Date: 2026-07-16

## 1. Dependency audit

See `COMPLETED_THEOREM_DEPENDENCY_AUDIT.md`.  It classifies every field of the
four former structures and records actual use by the historical proof.

## 2. Former structure fields eliminated

No field has yet been deleted, because the historical theorem remains API
compatible.  Its docstring now explicitly identifies it as conditional
assembly.  In the new deconditioned infrastructure, least badness and the
preceding-stage equivalence are theorems rather than fields.  The relative
adjacent predicate contains no fixed-bottom étaleness conclusion.

## 3. Actual selected-stage tower constructor

Not completed.  The general selected-factor transition construction needed by
it is now proved in `Conditional/SelectedFactorMaps.lean`, including projection,
original-map, section, identity, and composition compatibility.

## 4. Relative adjacent dichotomy

`SelectedAdjacentAlternative Sᵢ Sᵢ₁` is defined over `Sᵢ`.  It states
`Algebra.Etale Sᵢ Sᵢ₁` or genuine `QuadraticGenericFiberData` over `Sᵢ`; it does
not state fixed-bottom étaleness.

## 5. Least bad stage

`exists_firstBadStage` and
`CompletedSelectedStageTowerData.exists_firstBadStage` are proved.

## 6. Preceding-stage equivalence with the base

`CompletedSelectedStageTowerData.precedingStageEquivBase` is proved from stage
locality, stage finiteness, stage étaleness, and
`StrictHenselianEtaleLocalTrivialityPackage`.

## 7. Propagation away from the uniformizer

Not completed.  The historical tower-wide propagation package remains only in
the conditional theorem.  The precise missing standard ingredient is the tame
finite-étale fixed-algebra theorem described in the dependency audit.

## 8. Height-one ramification implication

Not completed.  The verified concrete DVR Kummer valuation obstruction is
available, but the project lacks the comparison identifying the localization
of the actual finite normal quadratic algebra with a Kummer presentation.

## 9. Horizontal parity

The historical theorem still derives parity through
`HorizontalQuadraticRamificationPackage`; therefore this is not counted as a
completed deconditioned deduction.

## 10. Actual quadratic data

The historical `actualSectionedQuadraticData_of_stage` assembles the data after
quadratic generic-fibre data and horizontal parity are supplied.  Transport of
relative quadratic data and deconditioned parity are not yet complete.

## 11. New actual completed theorem

`sectioned_finite_twoGroup_completedCover_isEtale_actual` is not proved and was
not introduced with weakened or conclusion-bearing assumptions.  The existing
`sectioned_finite_twoGroup_completedCover_isEtale` is explicitly documented as
conditional assembly, not as the completed local theorem.

## 12. Remaining external packages

Existing standard packages:

- `HenselianFiniteAlgebraDecomposition`;
- `StrictHenselianEtaleLocalTrivialityPackage`;
- `ExcellentCompletedBaseChangePackage`;
- `NormalLocalFactorPackage`;
- `HeightOneLocalizationDVRPackage`.

The smallest permissible additional atomic package is
`TameFiniteEtaleInvariantPackage`, for one actual finite étale algebra and one
actual finite group action of invertible order.  It has not been added merely
to make the final theorem compile.

The localization/Kummer comparison is not permissible as an `odd → not étale`
field; it still requires proof.

## 13. `#print axioms`

Kernel verification reports for
`selectedFactorMap_of_compatible_sections`,
`CompletedSelectedStageTowerData.exists_firstBadStage`, and
`CompletedSelectedStageTowerData.precedingStageEquivBase` exactly:

- `propext`;
- `Classical.choice`;
- `Quot.sound`.

## 14. Full build result

`lake build` completed successfully with 8,086 jobs.

## 15. Source hygiene

The Lean source contains no declaration-level `sorry` or `admit`, no custom
axiom, no unsafe declaration, and no `@[implemented_by]`.  The new modules are
imported by `RequestProject/Main.lean`.

## Blocker statement

The exact standard mathematical statement currently absent is:

> If `B` is a finite étale `A`-algebra with an action of a finite group `G` by
> `A`-algebra automorphisms and `|G|` is a unit in `A`, then the fixed
> intermediate `A`-algebra is finite étale over `A`.

Available hypotheses in the intended application are the actual localized
finite étale cover, the actual adjacent finite quotient action, and invertibility
of the group order (in particular `2`).  This obstacle is standard, not
Vasiu-specific.  Mathlib/project searches and the attempted Reynolds-idempotent
route are listed in the dependency audit.  The smallest permitted interface is
`TameFiniteEtaleInvariantPackage` parameterized by that one algebra and action.

Separately, the actual horizontal proof still needs the Vasiu-specific
localization-to-Kummer comparison.  Consequently the requested stopping rule
has not been reached, and this report does not claim otherwise.
