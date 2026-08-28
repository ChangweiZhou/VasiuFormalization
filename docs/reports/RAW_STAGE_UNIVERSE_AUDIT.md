# Raw-stage universe audit (new-prompt Prompt 1, §1)

## Scope

Audit of every occurrence in `RequestProject/Conditional` where the raw
completed stage universe (or a standard package universe keyed to it) was
previously **fixed to `0`**, forcing the preferred completed-local chain into a
small universe, together with the classification and generalization status.

The `RawCompletedTwoGroupStageSystem` universe order is now

```
RawCompletedTwoGroupStageSystem.{uR, uV, uGroup, uStage, uFactor}
```

* `uR` — completed base ring `R`;
* `uV` — DVR / local target `V`;
* `uGroup` — adjacent order-two quotient `AdjacentQuotient`;
* `uStage` — the raw semilocal stage `SemilocalStage` (new free universe);
* `uFactor` — the henselian decomposition `Factor` / selected completed factor
  (new free universe; introduced by generalizing
  `HenselianFiniteAlgebraDecomposition.Factor : Index → Type` to `Type*`).

Both `uStage` and `uFactor` are now independent of `uR`, `uV`, `uGroup`, and of
each other and of `0`.

## Classification of the original fixed-universe matches

The original audit command

```bash
rg -n \
  'RawCompletedTwoGroupStageSystem\.\{[^}]*0\}|LocalizationTameInvariantPackage\.\{0|TameFiniteEtaleInvariantPackage\.\{[^}]*0|StrictHenselianEtaleLocalTrivialityPackage\.\{[^}]*0' \
  RequestProject/Conditional
```

matched the following.  Every match is a **preferred theorem requiring
generalization (category 4)**; none was an unrelated universe-zero (category 2)
or a purely historical declaration (category 3).

| File | Declaration | Original | Generalized to |
|------|-------------|----------|----------------|
| `ActualEtaleAwayPropagation.lean` | `etaleAway_propagates_to_selectedStage` | `T.{u,v,uGroup,0}`, `L.{0,0,uGroup}`, `F.{u,0,uGroup}` | `T.{u,v,uGroup,uStage,uFactor}`, `L.{uStage,uStage,uGroup}`, `F.{u,uStage,uGroup}` |
| `ActualEtaleAwayPropagation.lean` | `etaleAway_propagates_to_constructedSelectedTower` | same | same |
| `SourceDerivedCompletedLocalTheorem.lean` | `sectioned_finite_twoGroup_completedCover_isEtale_actual` | `T.{u,v,uGroup,0}`, `H.{u,0}`, `Linv.{0,0,uGroup}`, `Ftame.{u,0,uGroup}` | `T.{u,v,uGroup,uStage,uFactor}`, `H.{u,uFactor}`, `Linv.{uStage,uStage,uGroup}`, `Ftame.{u,uStage,uGroup}` |
| `CompletedBranchComparison.lean` | `CompletedLocalCoverAdapter` (structure) | `T.{u,v,uGroup,0}` | `T.{u,v,uGroup,uStage,uFactor}` |
| `CompletedBranchComparison.lean` | `sectioned_finite_twoGroup_localCover_isFormallyEtale` | `T.{u,v,uGroup,0}`, `H.{u,0}`, `Linv.{0,0,uGroup}`, `Ftame.{u,0,uGroup}` | `T.{u,v,uGroup,uStage,uFactor}`, `H.{u,uFactor}`, `Linv.{uStage,uStage,uGroup}`, `Ftame.{u,uStage,uGroup}` |
| `WittLiftToCover.lean` | `WittLiftToCoverData` (field `tower`, `strictHenselianTriviality`, `localizationInvariant`, `tameInvariant`) | `tower.{uR,uV,uGroup,0}`, `strictHenselianTriviality.{uR,0}`, `localizationInvariant.{0,0,uGroup}`, `tameInvariant.{uR,0,uGroup}` | `tower.{uR,uV,uGroup,uStage,uFactor}`, `strictHenselianTriviality.{uR,uFactor}`, `localizationInvariant.{uStage,uStage,uGroup}`, `tameInvariant.{uR,uStage,uGroup}` |

The dependent packages `productLocalization`, `productEtaleFactor`,
`localBranchComparison`, `relativeData`, and `terminalRawComparison` of
`WittLiftToCoverData`, and `Lprod`/`Eprod` of the theorems, are stated relative
to `tower.stageDecomposition`, so they infer `uStage`/`uFactor` from the tower
automatically (no explicit `0` appeared and none is needed).

`StrictHenselianEtaleLocalTrivialityPackage.{uR, uFactor}` is the correct
universe: its `triviality` field quantifies over finite étale **local**
`R`-algebras `S : Type uFactor`, and in the preferred chain it is applied
precisely to the section-selected completed factor
`SelectedCompletedStage T.length : Type uFactor`.

## Underlying structural change

`HenselianFiniteAlgebraDecomposition` (in `StandardHenselianLocalAlgebra.lean`)
had `Factor : Index → Type` (universe `0`).  It is now `Factor : Index → Type*`
with a free factor universe.  This is what lets the selected completed factor
live in `Type uFactor` rather than `Type 0` (Prompt 1, §4) and, in turn, lets
the canonical raw stages — whose carrier is a nonzero-universe tensor product of
`A`, `B`, localizations, and `R` — be decomposed with factors in their own
universe.  One `▸`-cast proof in `CompletedAdjacentAlternative.lean`
(`completedAlgebra_equiv_selectedFactor_prod`) was adjusted from `simp` to
`dif_neg` to remain robust under the free factor universe.

## Post-generalization verification

```bash
rg -n 'RawCompletedTwoGroupStageSystem\.\{[^}]*0\}' RequestProject/Conditional
```

returns **no matches**.  There are no remaining historical stage-universe-zero
pins in the preferred path.  The full library builds, and
`RequestProject/Scratch/RawStageUniverseRegression.lean` witnesses genuine
polymorphism at pairwise-distinct `uR, uV, uGroup, uStage, uFactor`.
