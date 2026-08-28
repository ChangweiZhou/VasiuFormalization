# Localized Tame-Invariant Audit

## Actual adjacent data

For each `i < T.length`, `RawCompletedTwoGroupStageSystem` supplies:

- lower raw stage `T.SemilocalStage i`;
- upper raw stage `T.SemilocalStage (i + 1)`;
- finite group `T.AdjacentQuotient i`;
- the actual action `T.adjacentAction i hi` by lower-stage algebra automorphisms;
- `T.adjacentInvariant i hi : Algebra.IsInvariant ...`;
- `T.adjacentFinite i hi : Module.Finite ...`;
- `T.adjacentCardTwo i hi : Fintype.card ... = 2`.

No stagewise étale-away propagation theorem is stored in this data.

## Localized action

`Conditional/LocalizedTameInvariant.lean` constructs `localizedAdjacentAction` from the actual algebra action using localization of each automorphism. The constructor, algebra-map, and base-fixing formulas are proved as:

- `localizedAdjacentAction_mk`;
- `localizedAdjacentAction_algebraMap`;
- `localizedAdjacentAction_fixes_base`.

## Tameness

At order two, invertibility of the group order after localization reduces to invertibility of `2` in the localized base. Existing completed-stage constructors instead assume `IsUnit (2 : R)`; the current raw system does not contain a theorem identifying the vertical uniformizer with `2`, nor a direct hypothesis proving the localized card is a unit.

## Exact blocker: localized fixed-algebra identification

`Algebra.IsInvariant A B G` in Mathlib states surjectivity of `algebraMap A B` onto invariant elements. It does **not** state that `algebraMap A B` is injective. Consequently it gives a surjective map from `A` to the fixed subalgebra, not an algebra equivalence.

The current `RawCompletedTwoGroupStageSystem` has no injectivity/faithfulness field for `T.semilocalStageMap i`. Module-finiteness and `Algebra.IsInvariant` do not imply injectivity. Therefore the requested equivalence identifying the localized lower raw stage with the fixed subalgebra cannot be derived from the current structure.

This is not merely a missing API lemma: for a trivial action, any finite surjection `A → B` satisfies the Mathlib `Algebra.IsInvariant A B G` condition, while `A` need not be isomorphic to `B`. Localization does not repair this in general.

`LocalizationTameInvariantPackage` was therefore retained only as a narrow one-algebra fixed-ring identity interface. It contains no tower stage, propagation, selected factor, first-bad-stage statement, or final conclusion. It cannot honestly be applied to the actual raw stages until the raw adjacent data supplies an injective structure map (or the exact localized lower/fixed-algebra equivalence).

## Consequence

Because `localizedAdjacentInvariantEquiv` cannot be constructed, neither `etaleAway_descends_one_adjacentStage` nor reverse raw-tower propagation is derivable from the present hypotheses. No conclusion-bearing propagation package was introduced.
