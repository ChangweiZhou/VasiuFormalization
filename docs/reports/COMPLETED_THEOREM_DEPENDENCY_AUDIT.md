# Dependency audit for the conditional completed theorem

Date: 2026-07-16

This audit concerns the theorem currently named
`sectioned_finite_twoGroup_completedCover_isEtale` in
`RequestProject/Conditional/CompletedFirstBadStage.lean`.  Its docstring now
labels it a **conditional assembly theorem**, not the completed local
`(2)`-group theorem.

## `CompletedSelectedStageTowerData`

| field | classification | used by the final conditional proof? | audit |
|---|---|---:|---|
| `length` | definition/data | yes | Selects the asserted final stage. |
| `CompletedStage` | definition/data | yes | Carrier family. |
| `stageCommRing` | definition/data | yes | Installs ring instances. |
| `stageAlgebra` | definition/data | yes | Installs fixed-bottom algebra instances. |
| `stageLocal` | Vasiu-specific deduction (from selecting a henselian local factor; ultimately standard factor data) | **no** | Not used by the present final proof. |
| `stageFinite` | Vasiu-specific deduction from completed finite base change and factor finiteness | yes | Used only while assembling `ActualSectionedQuadraticNormalizationData`. |
| `stageDomain` | Vasiu-specific deduction from normal selected local factors | yes | Used for quadratic data and normalization. |
| `stageNormal` | Vasiu-specific deduction from excellence and factor normality | yes | Used only in the quadratic normalization data. |
| `stageFaithful` | Vasiu-specific deduction from the compatible map to `V` | yes | Used for fraction-ring/quadratic infrastructure. |
| `completedStageMap` | Vasiu-specific deduction from compatible selected factors | **no** | The present proof never mentions it. |
| `completedStageSection` | Vasiu-specific deduction from the selected factor | yes | Used as the section in actual quadratic normalization data. |
| `section_compatible` | Vasiu-specific deduction | **no** | The present proof never mentions it. |
| `zeroEquiv` | Vasiu-specific deduction from the bottom invariant stage and selected factor | yes | Used only in the length-zero case. |
| `adjacentDichotomy` | **desired conclusion in disguised/over-strengthened form** | yes, decisively | It asserts an absolute alternative over fixed `R`.  The actual adjacent theorem naturally supplies a relative alternative over stage `i`. |

The present proof does **not** choose a least bad stage.  It simply treats the
last positive stage as bad under contradiction.  Consequently it never uses
the preceding selected stage, `completedStageMap`, `section_compatible`, or the
strict-henselian trivialization of that preceding stage.  This is possible only
because `adjacentDichotomy` is stronger than the relative adjacent theorem
naturally supplied by the tower.

In particular, the answers to the specifically requested usage questions are:

- `completedStageMap`: no;
- `completedStageSection`: yes;
- `section_compatible`: no;
- `stageLocal`: no;
- `stageFinite`: yes;
- `stageNormal`: yes;
- the preceding stage: no.

## `CompletedTowerEtaleAwayStabilityPackage`

| field | classification | used? | audit |
|---|---|---:|---|
| `propagate` | **desired conclusion in disguised form** (a tower-wide Vasiu-specific deduction assembled from standard stability and tame invariants) | yes, decisively | It quantifies over the completed tower and every selected stage, and therefore is not an atomic standard theorem. |

The package must be removed from the preferred theorem.  The unresolved atomic
standard input is the tame fixed-algebra theorem recorded below.

## `HorizontalQuadraticRamificationPackage`

| field | classification | used? | audit |
|---|---|---:|---|
| `odd_not_etaleAway` | **desired conclusion in disguised form / principal Vasiu-specific horizontal deduction** | yes, decisively | It is exactly the implication from odd horizontal multiplicity to ramification that Prompt A requires to be proved by localization and the Kummer comparison. |

Thus `horizontalEven_of_etaleAwayUniformizer` presently only performs a logical
contrapositive; it does not contain the requested height-one argument.

## `CompletedTowerQuadraticBaseData`

| field | classification | used? | audit |
|---|---|---:|---|
| `uniformizer` | definition/data | yes | Vertical element. |
| `uniformizer_prime` | standard external theorem specialized to the completed regular local base | yes | Used in quadratic normalization data. |
| `uniformizer_irreducible` | standard external theorem/data about the compatible map to the DVR | yes | Used in quadratic normalization data. |

This package does not itself state the final conclusion, though an eventual
actual constructor should derive it from completed-local-base and DVR data.

## Verified deconditioning completed in this run

The following new declarations are proved without `sorry`:

- `SelectedAdjacentAlternative`, with base the preceding stage;
- `exists_firstBadStage`;
- `CompletedSelectedStageTowerData.exists_firstBadStage`;
- `CompletedSelectedStageTowerData.precedingStageEquivBase`, using
  `StrictHenselianEtaleLocalTrivialityPackage` exactly at the preceding stage;
- `relativeEtaleArm_contradicts_firstBad`, using composition of étale maps;
- `HenselianFiniteAlgebraDecomposition.factorProjection_surjective`;
- `factorization_index_eq_selected`;
- `selectedFactorMap_of_compatible_sections`;
- compatibility of the selected-factor map with sections, identities, and
  compositions.

These establish the map and least-bad-stage infrastructure required by the
actual tower, but do not yet construct the entire selected tower.

## Exact blocker/status of the requested actual theorem

`sectioned_finite_twoGroup_completedCover_isEtale_actual` has **not** been
stated or proved, because the current project does not yet have the standard
fixed-algebra theorem needed to derive away-from-uniformizer propagation.
The exact missing standard theorem is:

```lean
-- schematic exact mathematical type; action compatibility can equivalently be
-- expressed with `Algebra.IsInvariant` / an `AlgEquiv` action.
∀ (A B G : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [Finite G] [Group G] [MulSemiringAction G B]
  [SMulCommClass G A B],
  Module.Finite A B → Algebra.Etale A B →
  IsUnit (Nat.card G : A) →
  Algebra.Etale A (FixedPoints.subring B G)
```

For use in this project it should be introduced, if necessary, only as the
permitted atomic `TameFiniteEtaleInvariantPackage`, parameterized by one actual
finite étale algebra and one actual finite group action.  Searches performed:

- local declaration searches for `Algebra.Etale.comp`,
  `Algebra.Etale.baseChange`, and `Algebra.Etale.localization`;
- source searches in Mathlib and this repository for combinations of
  `fixed`, `invariant`, and `Etale`;
- the existing project declarations `isInvariant_baseChange_of_card_isUnit`
  and `isInvariant_baseChange_orderTwo` (these prove a fixed-ring identity
after base change, not étaleness of an invariant algebra).

No matching fixed-algebra étaleness theorem was found.  A direct proof was not
completed: it requires developing finite presentation/formal étaleness descent
for the Reynolds-idempotent fixed algebra.  This obstacle is standard
commutative algebra, not Vasiu-specific.

Even after supplying that standard theorem, two substantial assembly steps
remain and therefore the stopping rule has **not** been reached:

1. instantiate the completed stage algebras, decompositions, factor
   functoriality and relative adjacent actions uniformly from `TwoGroupTower`;
2. prove the Vasiu-specific localized-normalization comparison turning odd
   multiplicity of `QuadraticGenericFiberData.integralRepresentative` into
   non-étaleness.  The existing verified Kummer valuation theorem concerns a
   concrete Kummer quotient with a DVR-valued root and does not by itself
   identify the localization of the actual normal quadratic algebra with that
   quotient.

Accordingly, this audit does not claim completion of Prompt A.
