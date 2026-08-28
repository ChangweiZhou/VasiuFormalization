# Canonical completed stage maps, sections, and endpoints — report (new-prompt Round)

This report records the verified progress on the canonical completed two-group
tower construction and the precise remaining interfaces.  Everything listed as
*done* compiles under `lake build` with no `sorry`/`admit`/`unsafe`/
`implemented_by`.

## Prompt 1 — DONE (see `CANONICAL_TOWER_ENDPOINT_AND_INDEX_AUDIT.md`)

`RequestProject/Verified/TwoGroupTowerBaseEndpoints.lean`:

* `TwoGroupTower.stageInclAlgHom` (+ `stageInclAlgHom_apply`) — stage inclusion
  `A_i →ₐ[A] B`.
* `TwoGroupTower.adjacentAlgHom` (+ `adjacentAlgHom_apply`,
  `stageInclAlgHom_comp_adjacentAlgHom`) — adjacent map `A_i →ₐ[A] A_{i+1}`.
* `TwoGroupTower.zeroBaseAlgEquiv` (+ `zeroBaseAlgEquiv_apply`),
  `TwoGroupTower.zeroStageToBaseAlgEquiv` — the **true** zero-stage equivalence
  `A ≃ₐ[A] A_0`, requiring `Dquot : FiniteGroupQuotientData A B G` (Issue A).
* `TwoGroupTower.lastBaseAlgEquiv` (+ `lastBaseAlgEquiv_apply`,
  `lastBaseAlgEquiv_algebraMap`) — terminal equivalence `A_n ≃ₐ[A] B`.

`RequestProject/Conditional/GlobalCompletedTwoGroupTower.lean`:

* `canonicalStageIndex T i = min i T.n` (+ `_of_le/_of_lt/_zero/_length/
  _succ_of_lt/_succ_of_not_lt`) — the padded index (Issue B).
* `CanonicalGlobalStage`, `CanonicalRawCompletedStage` — padded global and
  completed stage types (local `letI` algebra instances, no global instance).

## Prompt 2 §1 — DONE (transition maps)

`RequestProject/Conditional/GlobalCompletedTwoGroupTower.lean`:

* `stageCongrAlgHom` — index-congruence `A`-algebra map.
* `canonicalGlobalStageMap` — the padded global transition map
  `A_{min i n} →ₐ[A] A_{min (i+1) n}` (adjacent map for `i < T.n`, identity after
  the end), with:
  * `canonicalGlobalStageMap_coe` — the unified underlying-element identity;
  * `canonicalGlobalStageMap_of_not_lt` — after `T.n` it is the index-congruence
    identity (no adjacent map invented past the end, Issue B).
* `canonicalRawCompletedStageMap` — the double base change (`A → A_p → R`) of the
  global transition map, with `canonicalRawCompletedStageMap_tmul` (pure-tensor
  formula).

### Instance-resolution note (design decision)

The tensor `R ⊗_{A_p} (A_p ⊗_A A_{min i n})` only resolves its `Semiring`/
`Algebra R` instances when the inner factor is spelled
`T.StageRing (canonicalStageIndex T i)` (not via the `CanonicalGlobalStage`
abbrev) and the local `A`-algebra instance is the plainly-keyed
`T.stageBaseAlgebra (canonicalStageIndex T i)`.  Spelling the inner factor with
the `CanonicalGlobalStage` head symbol makes the discrimination-tree lookup for
`Algebra A (CanonicalGlobalStage …)` miss during the deep tensor-instance search
(`Semiring` resolves but `Algebra R` does not).  `CanonicalGlobalStage` is kept
as a named abbreviation (definitionally equal), used where the head symbol does
not obstruct resolution.

## Prompt 2 §7 — DONE (endpoint comparisons)

`RequestProject/Conditional/CanonicalCompletedStageEndpoints.lean`:

* `stageCongrAlgEquiv` — index-congruence `A`-algebra equivalence.
* `canonicalStageZeroWholeEquiv` — the **whole** zero raw stage is `R`:
  `CanonicalRawCompletedStage T p R 0 ≃ₐ[R] R`, derived from
  `T.zeroBaseAlgEquiv Dquot` (Issue A) and two `Algebra.TensorProduct.rid`
  cancellations.  This is the whole-stage equivalence, before factor selection.
* `canonicalTerminalRawComparison` — the terminal comparison
  `CompletedRawTerminalComparison A B A_p R (CanonicalRawCompletedStage T p R T.n)`,
  **derived** from `T.lastBaseAlgEquiv` base-changed twice (not stored).

## Prompt 2 §2–§3 — DONE (over the Witt reduction prime)

`RequestProject/Conditional/CanonicalCompletedStageSections.lean`:

* `wittBaseAlgebraAV` — `Algebra A V` induced by `z.mapToDVR`.
* `stageToDVRAlgHom : CanonicalGlobalStage T i →ₐ[A] V` (+ `stageToDVRAlgHom_apply`),
  underlying ring hom `w.mapToCoverDVR ∘ stageIncl`, `commutes'` from `w.restricts`.
* `canonicalLocalizedStageSection :
    A_p ⊗_A (CanonicalGlobalStage T i) →ₐ[A_p] V` (+
  `canonicalLocalizedStageSection_tmul`), over
  `A_p = Localization.AtPrime (z.closedPrime π)`, via
  `Algebra.TensorProduct.lift`; the required `IsScalarTower A A_p V` is discharged
  from `localMapToDVR_comp_localization`.

## Prompt 2 §4–§6 — REMAINING (precise interface / blocker)

The localized inner-stage section above is stated over the **Witt reduction
prime** `z.closedPrime π`.  The `Algebra.TensorProduct.lift` needs
`IsScalarTower A A_p V`, i.e. that the localized base map `A_p → V` extends
`z.mapToDVR : A → V` — clean over `z.closedPrime π` via
`localMapToDVR_comp_localization`.

**The one exact blocker.**  The tower's base prime is the *contracted chosen
branch prime* `p := (w.chosenPrime π).comap (algebraMap A B)`, whereas the
localized base map `z.localMapToDVR` lives over the *Witt reduction prime*
`z.closedPrime π`.  These ideals are equal only **propositionally**
(`CoverWittLiftPointData.liesOver`, proved by `ext`), so
`Localization.AtPrime p` and `Localization.AtPrime (z.closedPrime π)` are equal
types only up to transport.  This is exactly the mismatch that the existing
`WittLiftToCoverData.completedEvaluation_restricts` field already records with
`HEq`.  Closing §3–§6 therefore requires threading this `HEq`/ideal-equality
transport through:

* `canonicalLocalizedStageSection` (agreement over `A` from `w.restricts` and
  `localMapToDVR_restricts_to_base`);
* `completedEvaluationOverLocalizedBase : R →ₐ[A_p] V` from
  `Dbase.compatibility` and the `HEq`;
* `canonicalCompletedStageSection` (outer tensor of the two);
* `canonicalCompletedStageSection_compatible` — split on `i < T.n`; in range use
  `stageSection_comp_adjacentHom`, after the end both maps are identities.  The
  section compatibility reduces to `canonicalGlobalStageMap_coe` (the underlying
  element is preserved), so the sections agree.

## Prompt 3 §1–§2 — DONE (padded adjacent quotient)

`RequestProject/Conditional/CanonicalAdjacentQuotient.lean`:

* `CanonicalAdjacentQuotient T i` — the padded quotient type (honest
  `T.AdjacentQuotient i hi` in range, `PUnit` after the end; **not** `Fin 2`).
* `canonicalAdjacentGroup`, `canonicalAdjacentFintype` — group/finite instances
  by cases.
* `canonicalAdjacentCardTwo` — in-range order two, reduced to
  `T.adjacentQuotient_card_eq_two`.

## Prompts 3 (§3–§5), 4, 5 — REMAINING

The base-changed completed adjacent actions (Prompt 3 §3–§5), assembly of
`RawCompletedTwoGroupStageSystem.ofGlobalTwoGroupTower` (Prompt 4), and
`WittLiftToCoverData.ofGlobalTwoGroupTower` (Prompt 5) build on the completed
sections (§4–§6 above) and are not yet started.

## Build status

`lake build` succeeds (8117 jobs); no `sorry`/`admit`/`unsafe`/`implemented_by`
in the new files.
