# Canonical Completed Adjacent Structure — Prompt 2 Final Report

Status of **Prompt 2** ("Instantiate the Second Base Change and Complete the Raw
Adjacent Structure").  All targets are complete and `sorry`-free.

File: `RequestProject/Conditional/CanonicalCompletedAdjacentSecondBaseChange.lean`.

| Target (§) | Declaration | Status |
|---|---|---|
| §1 | `canonicalRawCompletedStage_eq` | proved by `rfl` (nested-carrier identity `CanonicalRawCompletedStage T p R i = A_p ⊗_R? ... = TensorProduct A_p R (CanonicalLocalizedStage T p i)`) |
| §2 | `canonicalRawCompletedStageMap_eq_secondSimultaneous` | proved by `rfl` (the raw completed map *is* the generic `simultaneousBaseChangeMap` for `A' = R` over `A_p`) |
| §3 | `canonicalCompletedAdjacentAction` | proved (generic `simultaneousBaseChangeAction` applied to the localized action) |
| §4 | `canonicalCompletedAdjacentAction_tmul`, `canonicalCompletedAdjacentAction_fixes_lower` | proved |
| §6 | `canonicalAdjacentInvariant` | **proved** — `isInvariant_simultaneousBaseChange_orderTwo` with `canonicalLocalizedAdjacentInvariant`, `canonicalAdjacentCardTwo`, and the source-forwarded unit `IsUnit (2 : R)` |
| §7 | `canonicalAdjacentMapInjective` | **proved** — `injective_simultaneousBaseChange_of_flat` with `canonicalLocalizedAdjacentInjective` and `[Module.Flat A_p R]` |
| §8 | `canonicalAdjacentFinite` | **proved** — `moduleFinite_simultaneousBaseChange` with `canonicalLocalizedAdjacentFinite` |

All four adjacent fields required by `RawCompletedTwoGroupStageSystem`
(`adjacentAction`, `adjacentInvariant`, `adjacentMapInjective`, `adjacentFinite`)
are therefore available as clean instantiations of the generic exact-carrier
module, with no additional package.

`#print axioms` for `canonicalAdjacentInvariant` and `canonicalAdjacentFinite`
reports only `propext`, `Classical.choice`, `Quot.sound`.

## Central directive realized

> First prove the exact in-range map equality.  Then perform the two base changes
> as two clean instantiations of the generic theorem.

* **In-range map equality:** `canonicalGlobalStageMap_of_lt` (Prompt 1 §1).
* **First base change (`A → A_p`):** `canonicalLocalizedAdjacent{Action,Invariant,Injective,Finite}` (Prompt 1).
* **Second base change (`A_p → R`):** `canonicalCompletedAdjacentAction`,
  `canonicalAdjacent{Invariant,MapInjective,Finite}` (Prompt 2).

## Engineering note

The canonical stage carriers `CanonicalLocalizedStage` and
`CanonicalRawCompletedStage` are `abbrev`s whose bodies contain a local
`letI` (needed to give the inner `StageRing` its `A`-algebra structure).  The
resulting `let`-headed types are opaque to the instance discrimination tree, so
the base-changed `Algebra`/`Module`/`IsScalarTower` structures on these carriers
are supplied explicitly via ascribed `letI`s inside the two second-base-change
theorems, and the elaboration heartbeat limit is raised for `canonicalAdjacentFinite`.
This is a purely presentational device; the underlying instances are the generic
`simultaneousBaseChangeAlgebra` / `simultaneousBaseChange_isScalarTower`.

## Remaining (Prompts 3–5)

Not attempted in this run: `RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower`
(the full raw-system assembly, Prompt 3), `WittLiftToCoverData.ofGlobalTwoGroupTower`
(Prompt 4) and `gst_preabelian_finiteLevel_sourceDerived` (Prompt 5).  These are
downstream structural assemblies that consume the now-completed adjacent data.
